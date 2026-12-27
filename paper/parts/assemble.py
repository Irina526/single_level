from pathlib import Path
import sys
R=Path("/scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level")
P=R/"paper/parts"
pre=r'''\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{booktabs,array}
\usepackage{enumitem}
\usepackage{graphicx}
\usepackage[round]{natbib}
\usepackage[colorlinks,linkcolor=blue,citecolor=blue]{hyperref}
\raggedbottom

\newtheorem{theorem}{Theorem}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{assumption}{Assumption}
\newtheorem{example}[theorem]{Example}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}

\newcommand{\R}{\mathbb{R}}
\newcommand{\Prob}{\mathbb{P}}
\newcommand{\E}{\mathbb{E}}
\newcommand{\ones}{\mathbf{1}}
\newcommand{\KL}{\mathrm{KL}}
\newcommand{\LP}{\mathrm{LP}}
\newcommand{\RC}{\mathrm{RC}}
\newcommand{\risk}{\mathcal{R}}
\newcommand{\spn}{\operatorname{span}}
\newcommand{\rank}{\operatorname{rank}}
\newcommand{\cone}{\operatorname{cone}}
\newcommand{\rmin}{\rho_{\min}}

\title{When One Size Is Not Enough:\\ Decision-Focused Uncertainty Sets for Uncertain Constraints}
\author{[Authors]}
\date{December 26, 2026}

\begin{document}
\maketitle

'''
main=["00_abstract","01_intro","01b_related","01c_layout","02_setup","03_never","04_loss","05_data","06_mult","07_numerics","08_concl"]
app=["A_never","B_k1","C_move","A5_data","E_elliptical","F_generic","G_convex","H_targets","I_joint","J_nonlinear","K_learnmult","D_reserve"]
out=pre
def get(n):
    f=P/(n+".tex")
    if not f.exists(): print("MISSING",n); return ""
    return f.read_text().strip()+"\n\n"
for n in main: out+=get(n)
out+="\\appendix\n\n"
for n in app: out+=get(n)
out+="\\bibliographystyle{plainnat}\n\\bibliography{refs}\n\n\\end{document}\n"
Path(sys.argv[1]).write_text(out)
print(len(out.splitlines()),"lines")
