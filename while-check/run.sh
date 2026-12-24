#!/bin/sh
# Builds whilecheck. All programs in right must be accepted, and none in wrong: there the first line
# says a part of what whilecheck must answer. The files in unread cannot be read, and their first line
# says why. The proofs beside the programs are also checked by the kernel in lcore-hott. The runs are
# made three times: the program, its code on the stack machine, and the written code in awk.
set -eu
cd "$(dirname "$0")/.."
lake build whilecheck
check=.lake/build/bin/whilecheck
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c11 -O2 -o "$tmp/lcore" lcore-hott/core/*.c

fail() { echo "FAIL: $1"; exit 1; }

# right FILE: accepted, and the C kernel accepts the proofs too, but not of the opposite.
right() {
  name=$(basename "$1" .while)
  "$check" "$1" > "$tmp/$name.out" || fail "$1 is not accepted"
  "$check" --lcore "$1" > "$tmp/$name.terms" 2> /dev/null || fail "$1 with --lcore"
  n=$(grep -c ': proved in ' "$tmp/$name.out" || true)
  [ "$n" = "$(grep -c '_shown = ' "$tmp/$name.terms" || true)" ] || fail "$1: a proof is left out"
  [ "$n" = 0 ] && return
  "$tmp/lcore" < "$tmp/$name.terms" > "$tmp/$name.kernel" 2>&1 || fail "$1 in the C kernel"
  [ "$n" = "$(grep -c '^>* *need[0-9]*_shown : ' "$tmp/$name.kernel")" ] || fail "$1 in the C kernel"
  sed -e '/^:let need1_says/s/ true : Type)$/ @/' -e '/^:let need1_says/s/ false : Type)$/ true : Type)/' -e 's/ @$/ false : Type)/' "$tmp/$name.terms" > "$tmp/$name.not"
  "$tmp/lcore" < "$tmp/$name.not" > "$tmp/$name.kernel" 2>&1 || true
  grep -q "definition of 'need1_shown' failed" "$tmp/$name.kernel" || fail "$1: the C kernel accepts the opposite"
}

# wrong FILE: not accepted, for the reason in the first line.
wrong() {
  code=0
  "$check" "$1" > "$tmp/$(basename "$1").out" 2>&1 || code=$?
  [ $code = 1 ] || fail "$1 ends with $code"
  grep -qF -- "$(sed -n '1s/^-- //p' "$1")" "$tmp/$(basename "$1").out" || fail "$1: another answer"
}

# all WHAT FILE ..: at the same time
all() {
  what=$1; shift
  pids=
  for f; do "$what" "$f" & pids="$pids $!"; done
  bad=0
  for p in $pids; do wait "$p" || bad=1; done
  [ $bad = 0 ] || exit 1
}
all right while-check/right/*.while
echo "OK    $(ls while-check/right/*.while | wc -l | tr -d ' ') programs accepted, $(cat "$tmp"/*.terms | grep -c '_shown = ') conditions proved by hand"
all wrong while-check/wrong/*.while while-check/wrong/library/*.while
echo "OK    $(ls while-check/wrong/*.while while-check/wrong/library/*.while | wc -l | tr -d ' ') programs turned down"
all wrong while-check/unread/*.while
echo "OK    $(ls while-check/unread/*.while | wc -l | tr -d ' ') files that cannot be read"

# machine FILE VALUES: runs the code that --code writes, and gives the variables that are assigned to.
machine() {
  "$check" --code "while-check/right/$1.while" | awk -v values="$2" '
    { op[NR - 1] = $2; arg[NR - 1] = $3 }
    END {
      n = split(values, v, " ")
      for (k = 1; k <= n; k++) { split(v[k], w, "="); var[w[1]] = w[2] + 0 }
      i = 0
      while (i != NR) {
        o = op[i]; a = arg[i]; i++
        if (o == "push") s[++t] = a + 0
        else if (o == "load") s[++t] = var[a] + 0
        else if (o == "store") { var[a] = s[t--]; set[a] = 1 }
        else if (o == "jump") i = a + 0
        else if (o == "jumpz") { if (s[t--] == 0) i = a + 0 }
        else {
          b = s[t--]
          if (o == "add") s[t] += b
          else if (o == "sub") s[t] -= b
          else if (o == "mul") s[t] *= b
          else if (o == "le") s[t] = (s[t] <= b)
          else if (o == "eq") s[t] = (s[t] == b)
          else { print "unknown " o; exit }
        }
      }
      if (t) print "left on the stack"
      for (x in set) print x " = " var[x]
    }'
}

# runs FILE VALUES ANSWER
runs() {
  for how in --run --machine; do
    got=$("$check" $how "while-check/right/$1.while" $2 | tr '\n' ' ') || true
    [ "$got" = "$3 " ] || fail "$1 $how with $2: $got"
  done
  case $3 in *=*) ;; *) return ;; esac
  machine "$1" "$2" > "$tmp/machine"
  [ -s "$tmp/machine" ] || fail "$1 has no code"
  while read -r line; do
    case "$3 " in *"$line "*) ;; *) fail "$1 in awk with $2: $line" ;; esac
  done < "$tmp/machine"
}
runs sum n=10 "n = 10 i = 10 s = 55"
runs collatz n=27 "n = 27 x = 1 steps = 111 h = 1"
runs euclid "a=12 b=18" "a = 12 b = 18 g = 6 h = 6"
runs bound n=30 "n = 30 r = 5"
runs sort "x=7 y=3" "x = 3 y = 7 a = 7 b = 3 h = 2"
runs quadrant "x=-4 y=-5" "x = -4 y = -5 r = 20 z = -20"
runs sum n=-1 "what the program requires is not true of these values"
echo "OK    7 runs, of the programs and of their code"
