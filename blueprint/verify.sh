#!/usr/bin/env bash
# Reproduce the calculations for the pointwise comparison.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=0
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

compare() {
    local reference=$1
    shift
    echo "Checking $reference"
    "$@" > "$work/result"
    diff -u "$reference" "$work/result"
}

compile() {
    c++ -std=c++17 -O3 -Werror "$1.cpp" -o "$work/generator"
}

if [[ ! -f ../.lake/horn_group_data.json ]]; then
    python3 -B assets/horn_counts.py
fi

# Base cases, odd orders and the four intervals through exponent 18.
compare base_and_odd.log python3 -B base_and_odd.py
python3 -B assets/finite_group_counts.py
python3 -B assets/order_comparison_8192.py
python3 -B assets/order_comparison_16384.py
python3 -B assets/odd_order_comparison.py
compare exceptions_19_22_gl.tsv python3 -B exceptions_19_22_gl.py 6 7 8 9 10 11 12 13
compare small_cases_check.log python3 -B small_cases_check.py
compare small_cases_screen.log python3 -B small_cases_screen.py

# Compare each input before using the bundled copy in later steps.
compare simple_census.log python3 -B simple_census.py
compare chief_terminals.log python3 -B chief_terminals.py
compare mixed_finite.log python3 -B mixed_finite.py
compare exceptions_19_22_cofactors.log python3 -B exceptions_19_22_cofactors.py
sed -n '/^```python$/,/^```$/{ /^```/d; p; }' finite_s3_extensions.md > "$work/finite.py"
compare finite_s3_extensions.log python3 -B - < "$work/finite.py"
compare exception_normal_verified.log python3 -B exception_normal_counts.py
compare exception_s3_verified.log python3 -B exception_s3_layers.py 23 28
python3 -B transition_s3.py > "$work/transition"
python3 -B transition_normal.py >> "$work/transition"
diff -u transition_counts.log "$work/transition"
compare other_odd_23_32_ranks.tsv python3 -B other_odd_23_32_ranks.py 1 29
compare mixed_prime.log python3 -B mixed_prime.py

# Binary and mixed-order bounds.
compile assets/unweighted_finite_kernels
compare assets/unweighted_finite_kernels.tsv "$work/generator" 19 336
compile assets/map_depth_finite_kernels
compare assets/unweighted_map_depth_finite_kernels.tsv "$work/generator" 19 140
compile assets/equivariant_tower_rank_dp
compare assets/equivariant_tower_rank_dp_20_98.tsv "$work/generator" 20 98
compile assets/ordinary_depth_defined_rank_bounds
compare assets/ordinary_defined_ranks_19_63.tsv "$work/generator" 19 63
compare mixed_map_fast.tsv python3 -B mixed_incidence_fast.py 4 85
compile mixed_rank_generator
compare mixed_rank_ceilings.tsv "$work/generator" 19 98 mixed_map_fast.tsv
compare mixed_rank_bounds.tsv python3 -B mixed_ranks_direct.py
compare other_odd_23_32.log python3 -B other_odd_23_32.py
compare nonsolvable_middle.log python3 -B nonsolvable_middle.py
compare mixed_order_comparisons.log python3 -B mixed_screens.py
compare mixed_order_comparisons_original.log python3 -B mixed_screens.py --original
compare relative_three.log python3 -B relative_three.py 33 330

# All five families from exponent 331.
compare pointwise_cutoff_331.log python3 -B assets/pointwise_cutoff_331.py
echo "All pointwise checks passed."
