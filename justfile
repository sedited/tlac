default:
    @just --list

fetch-tlc:
    ./fetch-tlc.sh

test:
    tests/run.sh

bench *args:
    bench/run.sh {{args}}

mutation *mutants:
    tests/mutation/run.sh {{mutants}}
