{
  description = "Lean and Mathlib for the MS-EV0029 course project";

  # A plain Lake project. Unlike the course flake one directory up, nothing here
  # packages Lean or Mathlib: nix supplies elan, and elan and Lake do the rest
  # the way every other Mathlib project does it. That buys the standard
  # workflow -- the language server rebuilds imported project modules by itself,
  # and anyone can build the project without nix.
  #
  # Where things live, none of it in git or Syncthing:
  #   ~/.elan            toolchains, chosen by ./lean-toolchain. nixpkgs' elan
  #                      patchelfs what it downloads, so they run on NixOS.
  #   ~/.cache/mathlib   the downloaded Mathlib build cache.
  #   ./.lake            Mathlib's checkout and unpacked build, and ours.
  #                      Ignored by ./.gitignore and by the Syncthing ignores
  #                      in ~/.nixos (modules/syncthing/folders.nix).
  #
  # Mathlib is never compiled: `lake exe cache get` fetches its build.
  #
  # Updating Mathlib, the standard procedure: set `rev` in lakefile.toml to the
  # new tag, copy that tag's lean-toolchain over ours, then
  #   lake update && lake exe cache get
  # Do not run `lake update` without the cache get after it.
  inputs = {
    flake-parts.url = "github:hercules-ci/flake-parts";
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs =
    inputs@{ flake-parts, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
      perSystem =
        { pkgs, ... }:
        let
          # The same patched hx-lsp as the course flake: the patch and its
          # rationale live in ../nix, next to the snippets it serves.
          hx-lsp = pkgs.callPackage ../nix/hx-lsp.nix { };
        in
        {
          packages = {
            inherit hx-lsp;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.elan
              # Lake clones Mathlib and its dependencies; `cache get` downloads.
              pkgs.git
              pkgs.curl
              # Lean's unicode abbreviations (\to -> the arrow) as LSP snippet
              # completions, the second language server in helix/languages.toml.
              hx-lsp
            ];

            shellHook = ''
              # `nix develop` can be entered from anywhere inside the project,
              # so find this flake's directory rather than assuming $PWD is it.
              root=$PWD
              while [ "$root" != / ] && [ ! -f "$root/flake.nix" ]; do
                root=$(dirname "$root")
              done
              [ -f "$root/flake.nix" ] || root=$PWD

              if [[ $- == *i* ]]; then
                # Set last: NixOS /etc/bashrc defines its own PS1 while the shell
                # starts, so this has to be the final word.
                PS1='\u@\h \W > '
                if [ -d "$root/.lake/packages/mathlib/.lake/build" ]; then
                  printf 'Lean project via elan + Lake. Edit: hx <file>   Build: lake build\n'
                else
                  printf 'Mathlib is not fetched yet. Run once: lake exe cache get\n'
                fi
              fi
            '';
          };
        };
    };
}
