#!/usr/bin/env bash
# Fetch arXiv:1602.03501v3 and make ref/paper.txt, the text that all line numbers in this
# repository refer to. Needs curl and pdftotext (poppler-utils).
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p ref
curl -fsSL -o ref/algebraic-databases-1602.03501v3.pdf https://arxiv.org/pdf/1602.03501v3
pdftotext ref/algebraic-databases-1602.03501v3.pdf ref/paper.txt
echo "wrote ref/paper.txt"
