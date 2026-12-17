#!/bin/bash
#SBATCH --job-name=dfl-checks
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=1
#SBATCH --constraint=genoa
#SBATCH --mem=8G
#SBATCH --time=01:00:00
#SBATCH --output=slurm-%j.out
# Reruns the checks in dfl_when/checks, one after the other (about 15 minutes on one core).
# Output goes to out/checks/, the saved results in dfl_when/checks/*.txt are not touched.
#   from the repo root:   sbatch slurm/checks.sh              all checks
#                         sbatch slurm/checks.sh tight hard   only these
#   without slurm:        bash slurm/checks.sh tight
if [ -n "${SLURM_JOB_ID:-}" ]; then
  cd "$SLURM_SUBMIT_DIR" || exit 1
  module purge; module load anaconda3/2023.9; conda activate "${CONDA_ENV:-lropt_rev}"
fi
set -u
[ -d dfl_when/checks ] || { echo "start this from the repo root" >&2; exit 1; }
python -c "import sys,numpy,scipy,torch,ecos; print('python',sys.version.split()[0],'numpy',numpy.__version__,'scipy',scipy.__version__,'torch',torch.__version__,'ecos',ecos.__version__)" \
  || { echo "missing packages: pip install -r requirements.txt" >&2; exit 1; }
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p out/checks; fail=0
for c in ${@:-tight hard learncost learncost_ctx kl_contexts prices_move training lro_newsvendor lro_portfolio lro_inventory}; do
  a=""; [ "$c" = lro_inventory ] && a="200 20 ABCDE"
  [ "$c" = lro_portfolio ] && a="40"
  if python -u dfl_when/checks/$c.py $a > out/checks/$c.txt 2>&1; then echo "ok      $c"; else echo "FAILED  $c, see out/checks/$c.txt"; fail=1; fi
done
exit $fail
