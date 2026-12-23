cd ~/lean/goldberg-revisited-part6-lean
mv .lake/packages .lake/packages.copy && ln -s ~/lean/goldberg-hexa-entry/.lake/packages .lake/packages
bash scripts/p6check.sh > /tmp/p6check5.log 2>&1; st=$?
cat /tmp/p6check5.log
if ! grep -q "FINAL ok" /tmp/p6check5.log && grep -q "AXIOMS standard-only lines: 21; nonstandard: 0" /tmp/p6check5.log; then
  echo "SYMLINK comparator failed; restoring the real copy"
  rm .lake/packages && mv .lake/packages.copy .lake/packages
  export PATH=$HOME/.elan/bin:$PATH
  bash scripts/verify-comparator.sh > /tmp/p6comp5.log 2>&1; tail -15 /tmp/p6comp5.log; grep -q "Your solution is okay" /tmp/p6comp5.log && echo "COPY-RERUN comparator ok"
fi
