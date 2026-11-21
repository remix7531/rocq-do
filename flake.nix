# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT
{
  description = "Finite do notation for Rocq";

  nixConfig = {
    extra-substituters = [ "https://coq-community.cachix.org" ];
    extra-trusted-public-keys = [
      "coq-community.cachix.org-1:WBDHojv8FM6nI4ZMh43X+2g6j4WpAn+dFhjhWmLCgnA="
    ];
  };

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    flake-parts.inputs.nixpkgs-lib.follows = "nixpkgs";
  };

  outputs = inputs@{ flake-parts, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];

      perSystem = { pkgs, ... }:
        let
          rocq = pkgs.rocqPackages_9_2;
          # Dune uses the compiler and findlib to locate Rocq's built-in plugins.
          inherit (rocq.rocq-core) ocamlPackages;
          # nixpkgs selects a VsRocq language server only through Rocq 9.1 and marks the 9.2 build broken. Release 2.4.3 builds against Rocq 9.2.
          vsrocq = rocq.vsrocq-language-server.override { version = "2.4.3"; };
          # Elan users get Lean from test/lean-toolchain, so the Nix closure must provide that same release.
          leanToolchain = pkgs.lib.removeSuffix "\n" (builtins.readFile ./test/lean-toolchain);
          lean =
            assert pkgs.lib.assertMsg (leanToolchain == "leanprover/lean4:v${pkgs.lean4.version}")
              "test/lean-toolchain names ${leanToolchain}, but nixpkgs provides Lean ${pkgs.lean4.version}";
            pkgs.lean4;
          buildTools = [ pkgs.dune_3 ocamlPackages.ocaml ocamlPackages.findlib rocq.rocq-core ];
          package = pkgs.stdenv.mkDerivation {
            pname = "rocq-do";
            version = inputs.self.shortRev or "dev";
            src = inputs.self;
            nativeBuildInputs = buildTools;
            propagatedBuildInputs = [ rocq.ExtLib ];
            buildPhase = ''
              export XDG_CACHE_HOME="$TMPDIR/cache"
              dune build -j "$NIX_BUILD_CORES" @install @runtest-rocq
            '';
            installPhase = ''
              dune install --prefix "$out"
              mkdir -p "$out/lib/coq/${rocq.rocq-core.rocq-version}"
              ln -s ../user-contrib "$out/lib/coq/${rocq.rocq-core.rocq-version}/user-contrib"
            '';
            doInstallCheck = true;
            installCheckPhase = ''sh test/consumer/check.sh "$out/lib/coq/user-contrib"'';
          };
        in {
          packages.default = package;
          devShells.default = pkgs.mkShell {
            packages = buildTools ++ [ rocq.ExtLib lean vsrocq ];
          };
        };
    };
}
