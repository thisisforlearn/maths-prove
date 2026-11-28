#!/usr/bin/env python3
"""Assemble and upload a round's kernel-object progress folder. Author: Vaibhav."""
import argparse, json, shutil
from datetime import datetime, timedelta, timezone
from pathlib import Path
from huggingface_hub import CommitOperationAdd, HfApi

ROOT = Path(__file__).resolve().parent
HF_REPO = "neko-i-am-a-cat/chess-nnue"
SCHEMA = "collatz-kernel"


def stamp(round_no: int) -> str:
    ist = timezone(timedelta(hours=5, minutes=30))
    return f"{round_no}-{datetime.now(ist).strftime('%Y-%m-%dT%H-%M-%S-IST')}-vaibhav"


def stage_round(round_no: int) -> Path:
    name = stamp(round_no)
    stage = ROOT / "hf_upload_stage" / SCHEMA / name
    if stage.exists():
        shutil.rmtree(stage)
    for d in ("agent_logs", "critic_logs", "lean/Collatz", "ci"):
        (stage / d).mkdir(parents=True, exist_ok=True)

    for f in ("lakefile.lean", "lake-manifest.json", "lean-toolchain", "ci.ps1", "ci_check.lean"):
        if (ROOT / f).exists():
            shutil.copy2(ROOT / f, stage / "lean" / f)
    for f in sorted((ROOT / "Collatz").glob("*.lean")):
        shutil.copy2(f, stage / "lean" / "Collatz" / f.name)
    shutil.copy2(ROOT / "Collatz.lean", stage / "lean" / "Collatz" / "Collatz.lean")

    r = ROOT / f"round_{round_no:02d}"
    for src, dst in (("agent_summaries", "agent_logs"), ("critic_reports", "critic_logs")):
        p = r / src
        if p.exists():
            for f in sorted(p.iterdir()):
                if f.is_file():
                    shutil.copy2(f, stage / dst / f.name)
    for f in ("subgoal_dag.json",):
        if (r / f).exists():
            shutil.copy2(r / f, stage / f)
    ci = r / "ci"
    if ci.exists():
        for f in sorted(ci.iterdir()):
            if f.is_file():
                shutil.copy2(f, stage / "ci" / f.name)
    for f in ("STATUS.json", "ROUND_REPORT.md", "BLOCKER.md"):
        if (ROOT / f).exists():
            shutil.copy2(ROOT / f, stage / f)

    card = f"# Collatz kernel-object progress — round {round_no}\n\nAuthor: **Vaibhav** (https://github.com/thisisforlearn)\n\nRun: `{name}`\n\nBinary status only: see `STATUS.json`, `ROUND_REPORT.md`, `BLOCKER.md`, logs.\n"
    (stage / "README.md").write_text(card, encoding="utf-8")
    return stage


def upload(stage: Path) -> None:
    api = HfApi()
    ops = [
        CommitOperationAdd(
            path_in_repo=str(p.relative_to(stage.parent.parent)).replace("\\", "/"),
            path_or_fileobj=p.read_bytes(),
        )
        for p in stage.rglob("*") if p.is_file()
    ]
    api.create_commit(repo_id=HF_REPO, operations=ops,
                      commit_message=f"Collatz kernel-object round {stage.name} - Vaibhav",
                      repo_type="model")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--round", type=int, required=True)
    ap.add_argument("--no-upload", action="store_true")
    a = ap.parse_args()
    s = stage_round(a.round)
    print(f"STAGED: {s}")
    if not a.no_upload:
        upload(s)
        print(f"UPLOADED: {HF_REPO}")


if __name__ == "__main__":
    main()
