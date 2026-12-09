default:
    @just --list

fetch-tlc:
    ./fetch-tlc.sh

test:
    tests/run.sh

mutation *mutants:
    tests/mutation/run.sh {{mutants}}

bench *base:
    bench/run.sh {{base}}
