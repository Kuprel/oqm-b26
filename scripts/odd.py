"""Explore the odd-dimensional auxiliary inequality in THREE.md."""
from search import search

if __name__=="__main__":
    for d in (7,9,11,13,15):
        search(d,3,3,starts=4,steps=280,seed=d)
