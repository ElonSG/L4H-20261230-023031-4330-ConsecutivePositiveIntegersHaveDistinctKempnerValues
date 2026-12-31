#!/bin/sh
set -eu
kempner() {
    remaining=$1
    candidate=1
    while [ "$remaining" -gt 1 ]; do
        candidate=$((candidate + 1))
        a=$remaining
        b=$candidate
        while [ "$b" -ne 0 ]; do
            remainder=$((a % b))
            a=$b
            b=$remainder
        done
        remaining=$((remaining / a))
    done
    printf '%s' "$candidate"
}
for n in 81 625 2401 4096 531441; do
    s1=$(kempner "$n")
    s2=$(kempner "$((n + 1))")
    test "$s1" -ne "$s2"
    printf '%s %s %s\n' "$n" "$s1" "$s2"
done
