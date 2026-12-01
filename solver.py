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


def _vogel_transbordo(supply, demand, cost, allowed):
    n = len(supply)
    total_sup = sum(supply)
    total_dem = sum(demand)
    if total_sup != total_dem or total_sup == 0:
        return {"estado": "desbalanceado"}

    B = total_sup
    row_nodes = [i for i in range(n) if supply[i] > 0 or (supply[i] == 0 and demand[i] == 0)]
    col_nodes = [j for j in range(n) if demand[j] > 0 or (supply[j] == 0 and demand[j] == 0)]

    r_sup = [supply[i] + (B if supply[i] == 0 and demand[i] == 0 else 0) for i in row_nodes]
    c_dem = [demand[j] + (B if supply[j] == 0 and demand[j] == 0 else 0) for j in col_nodes]

    M = 10 ** 9
    m_rows, m_cols = len(row_nodes), len(col_nodes)
    mat = []
    for i in row_nodes:
        fila = []
        for j in col_nodes:
            if i == j:
                fila.append(0)
            elif allowed[i][j]:
                fila.append(cost[i][j])
            else:
                fila.append(M)
        mat.append(fila)

    rem_r = r_sup[:]
    rem_c = c_dem[:]
    active_r = [True] * m_rows
    active_c = [True] * m_cols
    alloc_matrix = [[0] * m_cols for _ in range(m_rows)]
    order_matrix = [[0] * m_cols for _ in range(m_rows)]
    asignaciones = []
    pasos = 0
    pen_init_r, pen_init_c = [], []

    while any(active_r) and any(active_c):
        pen_r = [-1] * m_rows
        for r in range(m_rows):
            if active_r[r]:
                vals = sorted(mat[r][c] for c in range(m_cols) if active_c[c])
                pen_r[r] = (vals[1] - vals[0]) if len(vals) >= 2 else vals[0]

        pen_c = [-1] * m_cols
        for c in range(m_cols):
            if active_c[c]:
                vals = sorted(mat[r][c] for r in range(m_rows) if active_r[r])
                pen_c[c] = (vals[1] - vals[0]) if len(vals) >= 2 else vals[0]

        if pasos == 0:
            pen_init_r = [p if p >= 0 else 0 for p in pen_r]
            pen_init_c = [p if p >= 0 else 0 for p in pen_c]

        max_r = max((p for p in pen_r if p >= 0), default=-1)
        max_c = max((p for p in pen_c if p >= 0), default=-1)

        if max_r >= max_c:
            r = pen_r.index(max_r)
            c = min((c for c in range(m_cols) if active_c[c]), key=lambda c: mat[r][c])
        else:
            c = pen_c.index(max_c)
            r = min((r for r in range(m_rows) if active_r[r]), key=lambda r: mat[r][c])

        qty = min(rem_r[r], rem_c[c])
        u, v = row_nodes[r], col_nodes[c]
        c_unit = mat[r][c]
        if qty > 0:
            if c_unit >= M:
                return {"estado": "infactible"}
            alloc_matrix[r][c] += qty
            order_matrix[r][c] = pasos + 1
            if u != v:
                asignaciones.append([u, v, qty, c_unit])

        rem_r[r] -= qty
        rem_c[c] -= qty
        pasos += 1

        if rem_r[r] == 0 and rem_c[c] == 0 and sum(active_r) > 1 and sum(active_c) > 1:
            active_r[r] = False
        elif rem_r[r] == 0:
            active_r[r] = False
        else:
            active_c[c] = False

    costo_vogel = sum(q * c for _, _, q, c in asignaciones)
    return {
        "estado": "ok",
        "costo": costo_vogel,
        "buffer": B,
        "pasos": pasos,
        "flujos": asignaciones,
        "row_nodes": row_nodes,
        "col_nodes": col_nodes,
        "r_sup": r_sup,
        "c_dem": c_dem,
        "cost_matrix": mat,
        "alloc_matrix": alloc_matrix,
        "order_matrix": order_matrix,
        "pen_filas": pen_init_r,
        "pen_cols": pen_init_c
    }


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
        "vogel": _vogel_transbordo(supply, demand, cost, enabled)
    })


if __name__ == "__main__":
    import sys

    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8") as handle:
            data = json.load(handle)
    else:
        data = json.load(sys.stdin)

    print(resolver(data["supply"], data["demand"], data["cost"], data.get("allowed")))