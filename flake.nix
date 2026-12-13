{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
      jar = pkgs: pkgs.fetchurl {
        url = "https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar";
        sha256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88";
      };
      deps = pkgs: with pkgs; [ jdk21_headless stdenv.cc coreutils gnugrep gawk findutils python3 ];
    in {
      packages = forAll (pkgs: {
        default = pkgs.stdenvNoCC.mkDerivation {
          pname = "tlac";
          version = "0.1";
          src = ./.;
          nativeBuildInputs = [ pkgs.makeWrapper ];
          installPhase = ''
            mkdir -p $out/share/tlac $out/bin
            cp -r *.java tlac_client.c tlac_cc.c tlac.sh rt $out/share/tlac/
            makeWrapper $out/share/tlac/tlac.sh $out/bin/tlac \
              --set-default TLA2TOOLS ${jar pkgs} \
              --prefix PATH : ${pkgs.lib.makeBinPath (deps pkgs)}
          '';
        };
      });

      apps = forAll (pkgs: {
        default = { type = "app"; program = "${self.packages.${pkgs.system}.default}/bin/tlac"; };
      });

      devShells = forAll (pkgs: {
        default = pkgs.mkShell {
          packages = deps pkgs ++ [ pkgs.just ];
          TLA2TOOLS = jar pkgs;
        };
      });
    };
}
