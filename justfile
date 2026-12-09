default:
    @just --list

fetch-tlc:
    ./fetch-tlc.sh

test:
    tests/run.sh && tests/max.sh

oracle:
    tests/oracle.sh

mutation *mutants:
    tests/mutation/run.sh {{mutants}}

bench *base:
    bench/run.sh {{base}}
