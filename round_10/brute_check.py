def step(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1

def orbit(n, k):
    for _ in range(k):
        n = step(n)
    return n

hits = [n for n in range(1, 1000001) if orbit(n, 10) == n]
print("10-step returns for 1..1000000:", hits)
