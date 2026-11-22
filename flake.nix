{
  description = "armada-charter: the Nix-built commit-boundary gate image (exophial docs/plans/nix-images.md, T3.x.b)";

  inputs = {
    # The nixpkgs revision that every repository of the Nix-images migration on this host
    # pins, so that the toolchain store paths are shared.
    nixpkgs.url = "github:NixOS/nixpkgs/ac62194c3917d5f474c1a844b6fd6da2db95077d";

    # Its own nixpkgs pin: it builds only the nix2container tool and skopeo, never the
    # image's contents.
    nix2container.url = "github:nlewo/nix2container/42d1df94f001a9416ef08be7b305144074aca9d2";
  };

  outputs =
    {
      nixpkgs,
      nix2container,
      ...
    }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      lib = pkgs.lib;
      n2c = nix2container.packages.${system}.nix2container;
      # The gate hands this flake a .git-free copy of the judged tree; cleanSource matters
      # only for a direct `nix build` in a checkout.
      gateSrc = pkgs.lib.cleanSource ./.;

      pins = import ./nix/pins.nix { inherit pkgs; };
      exophialGate = import ./nix/gate.nix {
        inherit
          pkgs
          lib
          n2c
          pins
          gateSrc
          ;
      };
    in
    {
      packages.${system} = {
        exophial-gate = exophialGate;
      };
    };
}
