/*
  armada-charter's commit-boundary gate image, built by Nix with nix2container
  (exophial docs/plans/nix-images.md; D1-D11):

    toolsLayer   bashInteractive, coreutils and the pinned Lean v4.35.0 toolchain
                 (lean, lake, leanc), with no elan (D11): lean-toolchain names this
                 version
    fhsLayer     /usr/bin/env, for the `#!/usr/bin/env bash` shebang of
                 .exophial/gate/gate.sh; /lib64/ld-linux-x86-64.so.2, the loader
                 that Lean names as the interpreter of every executable it links
                 (`lake exe decls`, the oracle entrypoint); and /tmp
    per commit   the judged tree, at /gate

  lake-manifest.json has no dependency, so the gate's build fetches nothing.
  `copyToPodman` copies only the layers that podman does not hold.
*/
{
  pkgs,
  lib,
  n2c,
  pins,
  gateSrc,
}:
let
  toolPaths = [
    (pkgs.dockerTools.fakeNss.override { extraGroupLines = [ "nogroup:x:65534:" ]; })
    pkgs.bashInteractive
    pkgs.coreutils
    pkgs.gnugrep
    pkgs.gnused
    pkgs.findutils
    pins.lean435
  ];

  toolsEnv = pkgs.buildEnv {
    name = "armada-charter-gate-tools";
    paths = toolPaths;
    ignoreCollisions = true;
  };
  toolsLayer = n2c.buildLayer { copyToRoot = [ toolsEnv ]; };

  fhsRoot = pkgs.runCommand "armada-charter-gate-fhs-root" { } ''
    mkdir -p $out/usr/bin $out/tmp $out/lib64
    ln -s ${pkgs.coreutils}/bin/env $out/usr/bin/env
    ln -s ${pkgs.glibc}/lib/ld-linux-x86-64.so.2 $out/lib64/ld-linux-x86-64.so.2
  '';
  fhsLayer = n2c.buildLayer {
    copyToRoot = [ fhsRoot ];
    layers = [ toolsLayer ];
  };

  # copyToRoot places a path's contents at the image root, so the tree is wrapped to land
  # at /gate.
  gateTree = pkgs.runCommand "armada-charter-gate-tree" { } ''
    mkdir -p $out/gate
    cp -r ${gateSrc}/. $out/gate/
  '';
in
n2c.buildImage {
  # A localhost/ name never resolves against a remote registry.
  name = "localhost/armada-charter-gate";
  layers = [
    toolsLayer
    fhsLayer
  ];
  copyToRoot = [ gateTree ];
  config = {
    WorkingDir = "/gate";
    Env = [
      "PATH=/bin"
      "HOME=/root"
    ];
  };
}
