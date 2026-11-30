"""Replay the exact small-order and univariate tail certificates."""
from finite import verify_upto
from symbolic import verify_tail


if __name__ == '__main__':
    verify_upto(255)
    verify_tail()
