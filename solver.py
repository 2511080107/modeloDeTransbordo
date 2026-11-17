import json

INF = 10 ** 18


def _min_cost_flow(n, balance, cost, allowed):
    source = n
    sink = n + 1
    size = n + 2
    graph = [[] for _ in range(size)]

    def add_edge(u, v, cap, c, original):
        graph[u].append([v, cap, c, len(graph[v]), cap if original else 0])
        graph[v].append([u, 0, -c, len(graph[u]) - 1, 0])

    total = 0
    for i in range(n):
        if balance[i] > 0:
            add_edge(source, i, balance[i], 0, False)
            total += balance[i]
        elif balance[i] < 0:
            add_edge(i, sink, -balance[i], 0, False)

    for i in range(n):
        for j in range(n):
            if i != j and allowed[i][j]:
                add_edge(i, j, INF, cost[i][j], True)

    flow = 0
    objective = 0
    iterations = 0

    while flow < total:
        dist = [INF] * size
        parent_v = [-1] * size
        parent_e = [-1] * size
        in_queue = [False] * size
        dist[source] = 0
        queue = [source]
        in_queue[source] = True

        while queue:
            u = queue.pop(0)
            in_queue[u] = False
            for k, edge in enumerate(graph[u]):
                v, cap, c = edge[0], edge[1], edge[2]
                if cap > 0 and dist[u] + c < dist[v]:
                    dist[v] = dist[u] + c
                    parent_v[v] = u
                    parent_e[v] = k
                    if not in_queue[v]:
                        in_queue[v] = True
                        queue.append(v)

        iterations += 1
        if dist[sink] >= INF:
            return {"estado": "infactible", "costo": None, "flujos": [], "iteraciones": iterations}

        delta = total - flow
        v = sink
        while v != source:
            delta = min(delta, graph[parent_v[v]][parent_e[v]][1])
            v = parent_v[v]

        v = sink
        while v != source:
            edge = graph[parent_v[v]][parent_e[v]]
            edge[1] -= delta
            graph[v][edge[3]][1] += delta
            v = parent_v[v]

        flow += delta
        objective += delta * dist[sink]

    flows = []
    for i in range(n):
        for edge in graph[i]:
            v, cap, original = edge[0], edge[1], edge[4]
            if original > 0 and v < n:
                used = original - cap
                if used > 0:
                    flows.append([i, v, used, cost[i][v]])

    return {"estado": "optimo", "costo": objective, "flujos": flows, "iteraciones": iterations}


def resolver(supply, demand, cost, allowed=None):
    n = len(supply)
    balance = [supply[i] - demand[i] for i in range(n)]

    if allowed is None:
        allowed = [[i != j for j in range(n)] for i in range(n)]

    enabled = [[i != j and allowed[i][j] for j in range(n)] for i in range(n)]
    full = _min_cost_flow(n, balance, cost, enabled)

    direct = [
        [enabled[i][j] and supply[i] > 0 and demand[j] > 0 for j in range(n)]
        for i in range(n)
    ]
    baseline = _min_cost_flow(n, balance, cost, direct)

    return json.dumps({
        "estado": full["estado"],
        "costo": full["costo"],
        "iteraciones": full["iteraciones"],
        "flujos": full["flujos"],
        "costo_directo": baseline["costo"],
        "flujos_directos": baseline["flujos"],
    })


if __name__ == "__main__":
    import sys

    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8") as handle:
            data = json.load(handle)
    else:
        data = json.load(sys.stdin)

    print(resolver(data["supply"], data["demand"], data["cost"], data.get("allowed")))
