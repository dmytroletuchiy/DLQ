"""Creates crates/dlq-core/tests/data/graph.db, the SQLite fixture of the tests.

Tables: node, arc (the minimal-path graph), and big: 3000 rows (interior
b-tree pages), one 10000-character label (an overflow chain), an INTEGER
PRIMARY KEY (the rowid alias) and one row with a NULL.
usage: python -I tools/make-sqlite-fixture.py
"""
import os
import sqlite3
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(sys.argv[0])))
path = os.path.join(root, "crates", "dlq-core", "tests", "data", "graph.db")
os.makedirs(os.path.dirname(path), exist_ok=True)
if os.path.exists(path):
    os.remove(path)
db = sqlite3.connect(path)
db.execute("PRAGMA page_size = 1024")
db.execute("CREATE TABLE node (point TEXT)")
db.execute('CREATE TABLE "arc" (beg TEXT, end_ TEXT, len INTEGER)')
db.execute("CREATE TABLE big (id INTEGER PRIMARY KEY, label TEXT, weight REAL)")
db.executemany("INSERT INTO node VALUES (?)", [(p,) for p in "abcde"])
db.executemany(
    "INSERT INTO arc VALUES (?, ?, ?)",
    [("a", "b", 10), ("a", "c", 4), ("c", "b", 4), ("b", "d", 2), ("c", "d", 9), ("d", "e", 3)],
)
rows = [(i, "x" * 10000 if i == 7 else f"row {i}", i / 4) for i in range(1, 3001)]
db.executemany("INSERT INTO big VALUES (?, ?, ?)", rows)
db.execute("INSERT INTO big VALUES (5000, NULL, 1.0)")
db.commit()
db.close()
print(path, os.path.getsize(path), "bytes")
