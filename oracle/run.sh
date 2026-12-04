#!/usr/bin/env bash
# Run every oracle/cql/<example>.cql (prefixed with the shared prelude) through CQL.
# Writes oracle/out/<example>.html (raw page) and oracle/expected/<example>.json.
set -euo pipefail
ORACLE="$(cd "$(dirname "$0")" && pwd)"
JAVA="${JAVA:-java}"   # set JAVA=/path/to/jdk-21/bin/java if java on PATH is not 21
JAR="$ORACLE/cql-src/build/libs/CQL-dev-all.jar"
mkdir -p "$ORACLE/out" "$ORACLE/expected"
for ex in "${@:-fig4_J ex7_8_PiG_J ex7_10_DeltaF_PiG_J ex7_7_SigmaH_J}"; do
  for e in $ex; do
    cat "$ORACLE/cql/00_typeside_schemas.cql" "$ORACLE/cql/$e.cql" > "$ORACLE/out/$e.full.cql"
    timeout 300 "$JAVA" -Djava.awt.headless=true -Dcql.precedence.padConstants=1 --add-opens java.base/java.lang=ALL-UNNAMED \
      -cp "$JAR" "$ORACLE/runner/RunCql.java" "$ORACLE/out/$e.full.cql" "$ORACLE/out/$e.html" \
      > "$ORACLE/out/$e.log" 2>&1 || echo "runner exit $? for $e"
    python3 -I "$ORACLE/runner/html2json.py" "$ORACLE/out/$e.html" "$ORACLE/expected/$e.json"
    echo "done $e"
  done
done
