const PY_SRC = `import json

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
            return {"estado": "infactible", "costo": None,
                    "flujos": [], "iteraciones": iterations}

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

    return {"estado": "optimo", "costo": objective,
            "flujos": flows, "iteraciones": iterations}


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


def resolver(supply, demand, cost, allowed):
    n = len(supply)
    balance = [supply[i] - demand[i] for i in range(n)]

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
`;

const TIPO = {o:{label:'Origen',color:'#2563eb'}, t:{label:'Transbordo',color:'#f59e0b'}, d:{label:'Destino',color:'#7c3aed'}};
const fmt = n => Number(n).toLocaleString('es-PE');
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

let nodes = [], cost = [], resultado = null, pyodide = null;

function makeInitial(){
  const types = ['o','o','t','t','d','d'];
  const sup = [10,10,0,0,0,0], dem = [0,0,0,0,10,10];
  nodes = types.map((t,i) => ({id:'N'+(i+1), nombre:tipoName(t,i), tipo:t, oferta:sup[i], demanda:dem[i]}));
  rebuildCost((i,j) => 1 + ((i*3 + j*5) % 9));
}
function tipoName(t,i){
  const p = t==='o'?'Origen':t==='t'?'Transbordo':'Destino';
  return p + ' ' + (i+1);
}
function defaultCost(i,j){ return 1 + ((i*3 + j*5) % 9); }
function rebuildCost(fill){
  const n = nodes.length, old = cost;
  cost = Array.from({length:n}, (_,i) => Array.from({length:n}, (_,j) => {
    if(i===j) return null;
    return old[i] && old[i][j] != null ? old[i][j] : (fill ? fill(i,j) : null);
  }));
}
function dirState(i,j){
  const a = cost[i][j] != null, b = cost[j][i] != null;
  return a && b ? 'both' : a ? 'forward' : b ? 'back' : 'none';
}
function setDirection(i,j,dir){
  if(i===j) return;
  if(dir==='none'){ cost[i][j]=null; cost[j][i]=null; return; }
  if(dir==='forward' || dir==='both'){
    if(cost[i][j]==null) cost[i][j]=defaultCost(i,j);
  } else cost[i][j]=null;
  if(dir==='back' || dir==='both'){
    if(cost[j][i]==null) cost[j][i]=defaultCost(j,i);
  } else cost[j][i]=null;
}
function enabledArcs(){
  let count=0;
  cost.forEach((row,i)=>row.forEach((v,j)=>{ if(i!==j && v!=null) count++; }));
  return count;
}

function updateMeta(){
  const c = {o:0,t:0,d:0}; nodes.forEach(n => c[n.tipo]++);
  const arcs = enabledArcs();
  document.getElementById('resumen').textContent = `${nodes.length} nodos · ${c.o} O / ${c.t} T / ${c.d} D · ${arcs} arcos`;
  const dc = document.getElementById('datosCompartidos');
  if(dc) dc.innerHTML = `Datos compartidos del Módulo 1: <b>${nodes.length}</b> nodos (${c.o} O / ${c.t} T / ${c.d} D) y <b>${arcs}</b> arcos. <a href="#mod-datos" data-goto="datos">Editar datos</a>`;
  const so = nodes.reduce((a,n)=>a+n.oferta,0), sd = nodes.reduce((a,n)=>a+n.demanda,0);
  document.getElementById('balanceAlert').innerHTML = so === sd
    ? `<div class="alert" style="background:var(--green-l);color:#047857">Oferta total = demanda total = <b>${fmt(so)}</b>. El problema está equilibrado.</div>`
    : `<div class="alert warn">Oferta total <b>${fmt(so)}</b> ≠ demanda total <b>${fmt(sd)}</b> (diferencia ${fmt(Math.abs(so-sd))}). Ajusta los valores antes de resolver.</div>`;
}

function renderNodes(){
  const tb = document.querySelector('#tabNodos tbody');
  tb.innerHTML = nodes.map((n,i) => `<tr class="${n.tipo==='o'?'cell-o':n.tipo==='t'?'cell-t':'cell-d'}">
    <td><b>${esc(n.id)}</b></td>
    <td><input type="text" data-i="${i}" data-k="nombre" value="${esc(n.nombre)}"></td>
    <td><select data-i="${i}" data-k="tipo">${Object.entries(TIPO).map(([k,v])=>`<option value="${k}" ${n.tipo===k?'selected':''}>${v.label}</option>`).join('')}</select></td>
    <td><input type="number" min="0" step="1" data-i="${i}" data-k="oferta" value="${n.oferta}"></td>
    <td><input type="number" min="0" step="1" data-i="${i}" data-k="demanda" value="${n.demanda}"></td>
    <td><button class="tiny" data-del="${i}" title="Eliminar nodo">✕</button></td>
  </tr>`).join('');
  updateMeta();
}

function renderCosts(){
  const n = nodes.length;
  const head = '<thead><tr><th>De ↓ / A →</th>' + nodes.map(x=>`<th>${esc(x.id)}</th>`).join('') + '</tr></thead>';
  const rows = nodes.map((x,i) => `<tr class="${x.tipo==='o'?'cell-o':x.tipo==='t'?'cell-t':'cell-d'}">
    <td><b>${esc(x.id)}</b> <span class="note">${esc(x.nombre)}</span></td>` + nodes.map((y,j) =>
      i===j ? '<td class="off">—</td>' :
      `<td><input class="cost${cost[i][j]==null?' no-route':''}" type="number" min="0" step="1" data-i="${i}" data-j="${j}" placeholder="∅" value="${cost[i][j] == null ? '' : cost[i][j]}"></td>`
    ).join('') + '</tr>').join('');
  document.getElementById('tabCostos').innerHTML = head + '<tbody>' + rows + '</tbody>';
  document.getElementById('matSize').textContent = `${n} × ${n} · ${enabledArcs()} arcos activos`;
}

function renderDirections(){
  const n = nodes.length;
  const head = '<thead><tr><th>i ↓ / j →</th>' + nodes.map(x=>`<th>${esc(x.id)}</th>`).join('') + '</tr></thead>';
  const opts = [['none','—'],['forward','→'],['back','←'],['both','↔']];
  const rows = nodes.map((x,i) => `<tr class="${x.tipo==='o'?'cell-o':x.tipo==='t'?'cell-t':'cell-d'}">
    <td class="pair"><b>${esc(x.id)}</b> · ${esc(x.nombre)}</td>` + nodes.map((y,j) => {
      if(i===j) return '<td class="off">—</td>';
      if(j<i) return '<td class="low">·</td>';
      const st = dirState(i,j);
      return `<td><div class="dirbtns">${opts.map(([k,label])=>
        `<button data-i="${i}" data-j="${j}" data-dir="${k}" class="${k==='none'?'none ':''}${st===k?'on':''}" title="${k==='none'?'Sin ruta':k==='forward'?esc(x.id)+' → '+esc(y.id):k==='back'?esc(y.id)+' → '+esc(x.id):'Ambas direcciones'}">${label}</button>`).join('')}</div></td>`;
    }).join('') + '</tr>').join('');
  document.getElementById('tabDir').innerHTML = head + '<tbody>' + rows + '</tbody>';
  document.getElementById('dirSize').textContent = `${enabledArcs()} de ${n*(n-1)} direcciones activas`;
}

function layout(){
  const groups = {o:[],t:[],d:[]};
  nodes.forEach((n,i)=>groups[n.tipo].push(i));
  const maxC = Math.max(1, ...Object.values(groups).map(a=>a.length));
  const H = Math.max(360, maxC*84 + 110);
  const top = 78, avail = H - top - 36;
  const xs = {o:130,t:410,d:690};
  const pos = Array(nodes.length);
  Object.keys(groups).forEach(t => groups[t].forEach((idx,k) => {
    pos[idx] = {x:xs[t], y: top + avail*(k+0.5)/groups[t].length};
  }));
  return {pos,H,groups};
}
function geom(a,b){
  const dx=b.x-a.x, dy=b.y-a.y, d=Math.hypot(dx,dy)||1, r=22;
  return {x1:a.x+dx/d*r, y1:a.y+dy/d*r, x2:b.x-dx/d*r, y2:b.y-dy/d*r, mx:(a.x+b.x)/2, my:(a.y+b.y)/2};
}
function principalArcs(){
  const res=[];
  nodes.forEach((a,i)=>nodes.forEach((b,j)=>{
    if(i===j) return;
    const ok = (a.tipo==='o' && (b.tipo==='t'||b.tipo==='d')) || (a.tipo==='t' && (b.tipo==='d'||b.tipo==='t'));
    if(ok && cost[i][j] != null) res.push([i,j]);
  }));
  return res;
}

function drawNetwork(flows){
  const svg = document.getElementById('network');
  const {pos,H,groups} = layout();
  svg.setAttribute('viewBox', `0 0 820 ${H}`);
  const showAll = document.getElementById('chkAll').checked && nodes.length <= 16;
  const r = nodes.length > 10 ? 18 : 22;

  let s = `<defs>
    <marker id="f" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="#d7dee9"/></marker>
    <marker id="m" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="#9aa9bd"/></marker>
    <marker id="g" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="#059669"/></marker>
  </defs>`;
  s += `<text x="130" y="34" text-anchor="middle" font-size="11" font-weight="800" letter-spacing="2" fill="#2563eb">ORÍGENES (${groups.o.length})</text>`;
  s += `<text x="410" y="34" text-anchor="middle" font-size="11" font-weight="800" letter-spacing="2" fill="#b45309">TRANSBORDO (${groups.t.length})</text>`;
  s += `<text x="690" y="34" text-anchor="middle" font-size="11" font-weight="800" letter-spacing="2" fill="#7c3aed">DESTINOS (${groups.d.length})</text>`;

  let drawn = principalArcs();
  if(showAll){
    drawn = [];
    for(let i=0;i<nodes.length;i++) for(let j=0;j<nodes.length;j++){
      if(i===j || cost[i][j]==null) continue;
      const p = geom(pos[i],pos[j]);
      s += `<line x1="${p.x1}" y1="${p.y1}" x2="${p.x2}" y2="${p.y2}" stroke="#cbd5e1" stroke-width="1" stroke-dasharray="4 4" marker-end="url(#f)" opacity=".8"><title>${esc(nodes[i].nombre)} → ${esc(nodes[j].nombre)} · c = ${cost[i][j]}</title></line>`;
    }
  }

  drawn.forEach(([i,j]) => {
    if(flows && flows.some(f=>f[0]===i && f[1]===j)) return;
    const p = geom(pos[i],pos[j]);
    s += `<line x1="${p.x1}" y1="${p.y1}" x2="${p.x2}" y2="${p.y2}" stroke="#a9b6c8" stroke-width="1.3" stroke-dasharray="4 4" marker-end="url(#m)" opacity=".62"><title>${esc(nodes[i].nombre)} → ${esc(nodes[j].nombre)} · c = ${cost[i][j]}</title></line>`;
  });

  if(flows){
    const max = Math.max(...flows.map(f=>f[2]),1);
    flows.forEach(([i,j,f,c]) => {
      const p = geom(pos[i],pos[j]);
      const w = 2 + 6*f/max;
      s += `<line x1="${p.x1}" y1="${p.y1}" x2="${p.x2}" y2="${p.y2}" stroke="#059669" stroke-width="${w}" stroke-linecap="round" marker-end="url(#g)" opacity=".92"><title>${esc(nodes[i].nombre)} → ${esc(nodes[j].nombre)}: ${fmt(f)} × ${c} = ${fmt(f*c)}</title></line>`;
      s += `<g><rect x="${p.mx-28}" y="${p.my-13}" width="56" height="19" rx="9" fill="#059669" stroke="#fff" stroke-width="2"/><text x="${p.mx}" y="${p.my+1}" text-anchor="middle" font-size="11" font-weight="800" fill="#fff">${fmt(f)}</text></g>`;
    });
  }

  nodes.forEach((n,i) => {
    const p = pos[i], col = TIPO[n.tipo].color;
    const extra = n.tipo==='o' ? '+'+fmt(n.oferta) : n.tipo==='d' ? '−'+fmt(n.demanda) : '±0';
    const fs = nodes.length>12 ? 9 : 11;
    s += `<circle cx="${p.x}" cy="${p.y}" r="${r+7}" fill="${col}" opacity=".13"/>`;
    s += `<circle cx="${p.x}" cy="${p.y}" r="${r}" fill="${col}"/>`;
    s += `<text x="${p.x}" y="${p.y+4}" text-anchor="middle" font-size="${nodes.length>12?9:12}" font-weight="800" fill="#fff">${esc(n.id)}</text>`;
    s += `<text x="${p.x}" y="${p.y+r+16}" text-anchor="middle" font-size="${fs}" font-weight="700" fill="#334155">${esc(n.nombre)}</text>`;
    s += `<text x="${p.x}" y="${p.y+r+29}" text-anchor="middle" font-size="${fs-1}" fill="#64748b">${extra}</text>`;
  });
  svg.innerHTML = s;
}

function syncFromDOM(){
  document.querySelectorAll('#tabNodos [data-k]').forEach(el => {
    const i = +el.dataset.i, k = el.dataset.k;
    if(k==='nombre') nodes[i].nombre = el.value;
    else if(k==='tipo') nodes[i].tipo = el.value;
    else nodes[i][k] = Math.max(0, Number(el.value)||0);
  });
  document.querySelectorAll('#tabCostos input').forEach(el => {
    const v = el.value.trim();
    cost[+el.dataset.i][+el.dataset.j] = v === '' ? null : Math.max(0, Number(v)||0);
  });
}
function refreshAll(clear=true){
  if(clear) clearResult();
  renderNodes(); renderCosts(); renderDirections(); updateMeta();
  drawNetwork(resultado ? resultado.flujos : null);
}
function clearResult(){
  resultado = null;
  document.getElementById('alertBox').innerHTML = '';
  document.getElementById('resultBody').innerHTML = '<div class="empty">Configura tus nodos y costos, luego pulsa <b>Resolver transbordo</b>.</div>';
  document.getElementById('vogelBody').innerHTML = '<div class="empty">Configura los datos en el Módulo 1 y pulsa <b>Calcular Vogel</b>.</div>';
  document.getElementById('vogelAlert').innerHTML = '';
  const b = document.getElementById('estadoRed'); b.textContent='Sin solución'; b.className='badge';
  const v = document.getElementById('estadoVogel'); v.textContent='Sin solución'; v.className='badge';
}

function applyStructure(no,nt,nd){
  const prev = nodes, prevCost = cost;
  const types = [...Array(no).fill('o'), ...Array(nt).fill('t'), ...Array(nd).fill('d')];
  const counts = {o:0,t:0,d:0};
  nodes = types.map((t,i) => {
    counts[t]++;
    const old = prev[i];
    return {id:'N'+(i+1), nombre: old && old.tipo===t ? old.nombre : tipoName(t,counts[t]-1), tipo:t,
            oferta: old && old.tipo===t ? old.oferta : (t==='o'?10:0),
            demanda: old && old.tipo===t ? old.demanda : (t==='d'?10:0)};
  });
  const n = nodes.length, old = prevCost;
  cost = Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>
    i===j ? null : (old[i] && old[i][j]!=null ? old[i][j] : 1+((i*3+j*5)%9))));
  refreshAll();
}

function runPython(){
  const sup = nodes.map(n=>n.oferta), dem = nodes.map(n=>n.demanda);
  const mat = cost.map(row => '[' + row.map(v => v==null ? 0 : v).join(',') + ']').join(',\n');
  const allowed = cost.map(row => row.map(v => v==null ? 0 : 1));
  const code = `supply = ${JSON.stringify(sup)}\ndemand = ${JSON.stringify(dem)}\ncost = [${mat}]\nallowed = ${JSON.stringify(allowed)}\nresolver(supply, demand, cost, allowed)`;
  return JSON.parse(pyodide.runPython(code));
}

async function solve(){
  syncFromDOM();
  const box = document.getElementById('alertBox'); box.innerHTML = '';
  const so = nodes.reduce((a,n)=>a+n.oferta,0), sd = nodes.reduce((a,n)=>a+n.demanda,0);
  const alerta = so===sd ? '' : `<div class="alert warn">Oferta ${fmt(so)} ≠ demanda ${fmt(sd)}. El resultado puede no atender toda la demanda.</div>`;
  if(nodes.length < 2){ box.innerHTML='<div class="alert err">Se necesitan al menos 2 nodos.</div>'; return; }
  if(!pyodide){ box.innerHTML='<div class="alert err">El motor Python aún no está listo o no se pudo cargar.</div>'; return; }
  const btn = document.getElementById('btnSolve'); const base = btn.textContent; btn.disabled=true; btn.textContent='Calculando…';
  try{
    const res = runPython();
    resultado = res;
    box.innerHTML = alerta;
    if(res.estado!=='optimo'){
      document.getElementById('resultBody').innerHTML='<div class="empty">No se encontró un flujo factible con estos datos.</div>';
      document.getElementById('estadoRed').textContent='Infactible'; drawNetwork(null); return;
    }
    renderResult(res);
    scrollToResult('resultados');
  }catch(err){
    box.innerHTML=`<div class="alert err">Error al calcular: ${esc(err.message||err)}</div>`;
  }finally{ btn.disabled=false; btn.textContent=base; }
}

function scrollToResult(id){
  const el = document.getElementById(id);
  if(el) el.scrollIntoView({behavior:'smooth', block:'start'});
}

async function solveVogel(){
  syncFromDOM();
  const box = document.getElementById('vogelAlert'); box.innerHTML = '';
  const estado = document.getElementById('estadoVogel');
  if(nodes.length < 2){ box.innerHTML='<div class="alert err">Se necesitan al menos 2 nodos.</div>'; return; }
  if(!pyodide){ box.innerHTML='<div class="alert err">El motor Python aún no está listo o no se pudo cargar.</div>'; return; }
  const so = nodes.reduce((a,n)=>a+n.oferta,0), sd = nodes.reduce((a,n)=>a+n.demanda,0);
  if(so !== sd){
    document.getElementById('vogelBody').innerHTML='<div class="alert warn">El método de Vogel requiere que la oferta total sea igual a la demanda total. Ajusta los datos en el Módulo 1.</div>';
    estado.textContent='Desbalanceado'; estado.className='badge warn';
    scrollToResult('vogelBody');
    return;
  }
  const btn = document.getElementById('btnVogel'); const base = btn.textContent; btn.disabled=true; btn.textContent='Calculando…';
  try{
    const res = runPython();
    if(res.estado!=='optimo' || !res.vogel || res.vogel.estado!=='ok'){
      const msg = res.vogel && res.vogel.estado==='desbalanceado'
        ? 'La oferta total no coincide con la demanda total.'
        : 'No se pudo construir una solución inicial factible con Vogel para esta red.';
      document.getElementById('vogelBody').innerHTML=`<div class="alert warn">${msg}</div>`;
      estado.textContent='No factible'; estado.className='badge warn';
      scrollToResult('vogelBody');
      return;
    }
    renderVogel(res);
    scrollToResult('vogelBody');
  }catch(err){
    box.innerHTML=`<div class="alert err">Error al calcular: ${esc(err.message||err)}</div>`;
    estado.textContent='Error'; estado.className='badge warn';
  }finally{ btn.disabled=false; btn.textContent=base; }
}

function renderResult(r){
  const ahorro = r.costo_directo - r.costo;
  const pct = r.costo_directo ? ahorro/r.costo_directo*100 : 0;
  const rows = r.flujos.map(([i,j,f,c]) => `<tr>
    <td><b>${esc(nodes[i].id)}</b> → <b>${esc(nodes[j].id)}</b> <span class="note">(${esc(nodes[i].nombre)} → ${esc(nodes[j].nombre)})</span></td>
    <td>${fmt(f)}</td><td>${fmt(c)}</td><td><b>${fmt(f*c)}</b></td></tr>`).join('');
  document.getElementById('resultBody').innerHTML = `
    <div class="grid" style="grid-template-columns:repeat(auto-fit,minmax(210px,1fr));margin-bottom:18px">
      <div class="kpi green"><div class="lbl">Costo total óptimo</div><div class="val">${fmt(r.costo)}</div><div class="hint">Flujo de costo mínimo</div></div>
      <div class="kpi blue"><div class="lbl">Ahorro vs. envío directo</div><div class="val">${fmt(ahorro)}</div><div class="hint">${pct.toFixed(1)}% menos que ${fmt(r.costo_directo)}</div></div>
      <div class="kpi amber"><div class="lbl">Rutas activas</div><div class="val">${r.flujos.length}</div><div class="hint">${r.iteraciones} iteraciones</div></div>
    </div>
    <div class="grid g2">
      <div class="card"><div class="result-head"><h3>Plan óptimo de envíos</h3><span class="badge ok">Factible y óptimo</span></div>
        <div class="scroll"><table><thead><tr><th>Ruta</th><th>Flujo</th><th>Costo unit.</th><th>Costo parcial</th></tr></thead>
        <tbody>${rows}<tr><td><b>Total</b></td><td></td><td></td><td><b>${fmt(r.costo)}</b></td></tr></tbody></table></div></div>
      <div class="card"><h3>Impacto del transbordo</h3><div class="bars">
        <div class="bar-row"><div class="bar-top"><span>Solo origen → destino</span><b>${fmt(r.costo_directo)}</b></div><div class="bar before"><span style="width:100%"></span></div></div>
        <div class="bar-row"><div class="bar-top"><span>Red completa</span><b>${fmt(r.costo)}</b></div><div class="bar after"><span style="width:${r.costo_directo?(r.costo/r.costo_directo*100).toFixed(1):0}%"></span></div></div>
      </div><p class="note" style="margin-top:18px">La comparación usa únicamente rutas desde nodos con oferta hacia nodos con demanda; la diferencia muestra el valor de permitir transbordo.</p></div>
    </div>`;
  const b=document.getElementById('estadoRed'); b.textContent='Óptimo: '+fmt(r.costo); b.className='badge ok';
  drawNetwork(r.flujos);
}

function renderVogel(r){
  const v = r.vogel;
  const box = document.getElementById('vogelBody');
  if(!v || v.estado !== 'ok'){
    box.innerHTML = `<div class="alert warn">El método de Vogel requiere que la oferta total sea igual a la demanda total y que exista una ruta factible sin penalización infinita en la tabla equivalente.</div>`;
    return;
  }

  const diff = v.costo - r.costo;
  const esOptimo = diff === 0;
  const pct = r.costo ? (diff / r.costo * 100) : 0;

  // Tabla 1: asignaciones de Vogel (costo, cantidad y paso en cada celda)
  const colHeaders = v.col_nodes.map(j => `<th>${esc(nodes[j].id)}<br><span style="font-weight:400;text-transform:none">${esc(nodes[j].nombre)}</span></th>`).join('');
  const tableRows = v.row_nodes.map((i, rIdx) => {
    const cells = v.col_nodes.map((j, cIdx) => {
      const cVal = v.cost_matrix[rIdx][cIdx];
      const aVal = v.alloc_matrix[rIdx][cIdx];
      const order = v.order_matrix ? v.order_matrix[rIdx][cIdx] : 0;
      const costTxt = cVal >= 1e8 ? 'M (sin ruta)' : fmt(cVal);
      if (aVal > 0) {
        const isSelf = i === j;
        return `<td style="background:${isSelf ? '#fffbeb' : '#f0fdf4'}">
          <div class="vcell">
            <span class="vcell-cost">c = ${costTxt}</span>
            <span class="vcell-qty${isSelf ? ' buffer' : ''}">${fmt(aVal)}</span>
            <span class="vcell-step">${isSelf ? 'reserva sin usar' : 'Paso ' + order}</span>
          </div>
        </td>`;
      }
      return `<td class="vcell-empty"><span class="vcell-cost">c = ${costTxt}</span></td>`;
    }).join('');

    const penR = v.pen_filas[rIdx] >= 1e8 ? 'M' : fmt(v.pen_filas[rIdx]);
    return `<tr>
      <td><b>${esc(nodes[i].id)}</b> · ${esc(nodes[i].nombre)}</td>
      ${cells}
      <td><b>${fmt(v.r_sup[rIdx])}</b></td>
      <td style="background:#eff6ff;color:#1d4ed8;font-weight:700">${penR}</td>
    </tr>`;
  }).join('');

  const demRow = `<tr>
    <td><b>Demanda a cubrir</b></td>
    ${v.c_dem.map(d => `<td><b>${fmt(d)}</b></td>`).join('')}
    <td><b>${fmt(v.r_sup.reduce((a,b)=>a+b,0))}</b></td>
    <td class="off">—</td>
  </tr>`;

  const penColRow = `<tr>
    <td style="background:#eff6ff;color:#1d4ed8;font-weight:700">Penalización de columna</td>
    ${v.pen_cols.map(p => `<td style="background:#eff6ff;color:#1d4ed8;font-weight:700">${p >= 1e8 ? 'M' : fmt(p)}</td>`).join('')}
    <td class="off">—</td>
    <td class="off">—</td>
  </tr>`;

  // Tabla 2: envíos físicos reales (sin la reserva ficticia)
  const realRows = v.flujos.map(([i,j,f,c]) => `<tr>
    <td><b>${esc(nodes[i].id)}</b> → <b>${esc(nodes[j].id)}</b> <span class="note">(${esc(nodes[i].nombre)} → ${esc(nodes[j].nombre)})</span></td>
    <td>${fmt(f)}</td><td>${fmt(c)}</td><td><b>${fmt(f*c)}</b></td></tr>`).join('');

  // Interpretación en lenguaje sencillo
  const estadoTexto = esOptimo
    ? `<b>1. Calidad de la solución:</b> Vogel encontró directamente la <b>mejor solución posible (${fmt(v.costo)})</b>. No hace falta optimizar más: el plan ya es de costo mínimo.`
    : `<b>1. Calidad de la solución:</b> Vogel obtuvo una solución inicial de <b>${fmt(v.costo)}</b>, que es una buena base pero no la mejor. El óptimo real es <b>${fmt(r.costo)}</b>, así que hay una diferencia de <b>${fmt(diff)}</b> (+${pct.toFixed(1)}%) que se podría reducir con un paso de optimización adicional.`;

  const rutasResumen = v.flujos.map(([i,j,f]) => `<b>${fmt(f)}</b> uds. de ${esc(nodes[i].id)} a ${esc(nodes[j].id)}`).join(', ');

  box.innerHTML = `
    <div class="grid g3" style="margin-bottom:18px">
      <div class="kpi blue"><div class="lbl">Costo de la solución Vogel</div><div class="val">${fmt(v.costo)}</div><div class="hint">${esOptimo ? 'Es la mejor solución posible' : '+' + fmt(diff) + ' por encima del óptimo'}</div></div>
      <div class="kpi amber"><div class="lbl">Reserva en nodos de transbordo</div><div class="val">${fmt(v.buffer)}</div><div class="hint">Capacidad ficticia B</div></div>
      <div class="kpi green"><div class="lbl">Tramos con envío real</div><div class="val">${v.flujos.length}</div><div class="hint">${v.pasos} celdas usadas en la tabla</div></div>
    </div>

    <div class="stack" style="margin-bottom:18px">
      <div class="card">
        <div class="result-head">
          <h3>Tabla 1 · Asignaciones paso a paso</h3>
          <span class="badge ${esOptimo ? 'ok' : 'warn'}">${esOptimo ? 'Óptimo directo' : 'Solución inicial'}</span>
        </div>
        <p class="note" style="margin-bottom:8px">Cada celda muestra tres cosas: el <b>costo unitario</b> (c), la <b>cantidad asignada</b> y el <b>número de paso</b> en que Vogel la eligió. Las celdas verdes son envíos reales; las ámbar de la diagonal son reserva que no se usó.</p>
        <div class="vlegend">
          <span><i class="sw green"></i>Unidades enviadas (con su paso)</span>
          <span><i class="sw amber"></i>Reserva no usada (diagonal)</span>
          <span><i class="sw cost"></i>Costo unitario de la ruta</span>
        </div>
        <div class="scroll">
          <table class="matrix">
            <thead><tr><th>Origen ↓ / Destino →</th>${colHeaders}<th>Oferta<br>disponible</th><th>Penalización<br>de fila</th></tr></thead>
            <tbody>${tableRows}${demRow}${penColRow}</tbody>
          </table>
        </div>
      </div>

      <div class="card">
        <div class="result-head">
          <h3>Tabla 2 · Envíos reales e interpretación</h3>
          <span class="badge ok">Costo: ${fmt(v.costo)}</span>
        </div>
        <div class="scroll" style="margin-bottom:16px">
          <table>
            <thead><tr><th>Tramo (de → a)</th><th>Unidades</th><th>Costo unitario</th><th>Costo parcial</th></tr></thead>
            <tbody>${realRows}<tr><td><b>Total Vogel</b></td><td></td><td></td><td><b>${fmt(v.costo)}</b></td></tr></tbody>
          </table>
        </div>
        <div class="alert" style="margin-bottom:0;background:${esOptimo ? 'var(--green-l);color:#047857' : 'var(--blue-l);color:#1e40af'}">
          <p style="margin:0 0 8px">${estadoTexto}</p>
          <p style="margin:0 0 8px"><b>2. Uso de la reserva (B = ${fmt(v.buffer)}):</b> Para que un nodo de transbordo pueda recibir y reenviar, se le agregó una capacidad ficticia de ${fmt(v.buffer)} unidades. Las celdas ámbar de la diagonal muestran la parte de esa reserva que no fue necesario usar.</p>
          <p style="margin:0"><b>3. Distribución logística resultante:</b> El plan mueve ${rutasResumen || '0 unidades'} para cubrir toda la demanda al menor costo inicial posible.</p>
        </div>
      </div>
    </div>`;

  const estado = document.getElementById('estadoVogel');
  estado.textContent = 'Costo: ' + fmt(v.costo);
  estado.className = 'badge ' + (esOptimo ? 'ok' : 'warn');
}

document.getElementById('pyCode').textContent = PY_SRC;
makeInitial();
renderNodes(); renderCosts(); renderDirections(); drawNetwork(null);

document.getElementById('tabNodos').addEventListener('input', e => {
  const el=e.target; if(!el.dataset.k) return;
  syncFromDOM(); clearResult(); updateMeta(); drawNetwork(null);
});
document.getElementById('tabNodos').addEventListener('change', e => {
  const el=e.target; if(!el.dataset.k) return;
  syncFromDOM(); clearResult();
  if(el.dataset.k==='tipo'){ renderNodes(); renderCosts(); renderDirections(); }
  updateMeta();
  drawNetwork(null);
});
document.getElementById('tabNodos').addEventListener('click', e => {
  const btn=e.target.closest('[data-del]'); if(!btn) return;
  syncFromDOM(); nodes.splice(+btn.dataset.del,1); rebuildCost(); refreshAll();
});
document.getElementById('tabCostos').addEventListener('change', e => {
  if(!e.target.dataset.i) return;
  syncFromDOM(); clearResult(); updateMeta(); renderDirections(); drawNetwork(null);
});
document.getElementById('tabDir').addEventListener('click', e => {
  const btn = e.target.closest('[data-dir]'); if(!btn) return;
  syncFromDOM();
  setDirection(+btn.dataset.i, +btn.dataset.j, btn.dataset.dir);
  clearResult(); renderCosts(); renderDirections(); updateMeta(); drawNetwork(null);
});
document.getElementById('btnAllDir').addEventListener('click', () => {
  syncFromDOM();
  for(let i=0;i<nodes.length;i++) for(let j=i+1;j<nodes.length;j++) setDirection(i,j,'both');
  clearResult(); renderCosts(); renderDirections(); updateMeta(); drawNetwork(null);
});
document.getElementById('btnNoDir').addEventListener('click', () => {
  syncFromDOM();
  for(let i=0;i<nodes.length;i++) for(let j=i+1;j<nodes.length;j++) setDirection(i,j,'none');
  clearResult(); renderCosts(); renderDirections(); updateMeta(); drawNetwork(null);
});
document.getElementById('chkAll').addEventListener('change', () => drawNetwork(resultado?resultado.flujos:null));
document.getElementById('btnStruct').addEventListener('click', () => {
  const no=Math.max(0,Math.min(12,+document.getElementById('nO').value||0));
  const nt=Math.max(0,Math.min(12,+document.getElementById('nT').value||0));
  const nd=Math.max(0,Math.min(12,+document.getElementById('nD').value||0));
  if(no+nt+nd<2){ document.getElementById('alertBox').innerHTML='<div class="alert err">Se necesitan al menos 2 nodos.</div>'; return; }
  applyStructure(no,nt,nd);
});
document.getElementById('btnAdd').addEventListener('click', () => {
  syncFromDOM();
  const i=nodes.length;
  nodes.push({id:'N'+(i+1), nombre:'Nodo '+(i+1), tipo:'t', oferta:0, demanda:0});
  rebuildCost(); refreshAll();
});
document.getElementById('btnReset').addEventListener('click', () => {
  nodes=[]; cost=[]; makeInitial(); refreshAll();
});
document.getElementById('btnSolve').addEventListener('click', solve);
document.getElementById('btnVogel').addEventListener('click', solveVogel);

function showModule(name){
  document.querySelectorAll('.module').forEach(m => m.classList.toggle('hidden', m.dataset.module !== name));
  document.querySelectorAll('.mod-btn').forEach(b => b.classList.toggle('active', b.dataset.mod === name));
  const nav = document.getElementById('moduleNav');
  if(nav){
    const y = nav.getBoundingClientRect().top + window.pageYOffset - 12;
    window.scrollTo({top: Math.max(0, y), behavior:'smooth'});
  }
}
document.getElementById('moduleNav').addEventListener('click', e => {
  const b = e.target.closest('[data-mod]'); if(!b) return; showModule(b.dataset.mod);
});
document.addEventListener('click', e => {
  const g = e.target.closest('[data-goto]'); if(!g) return;
  e.preventDefault(); showModule(g.dataset.goto);
});

async function main(){
  const dot=document.getElementById('dot'), txt=document.getElementById('motorTxt');
  try{
    pyodide=await loadPyodide({indexURL:'https://cdn.jsdelivr.net/pyodide/v314.0.7/full/'});
    pyodide.runPython(PY_SRC);
    dot.className='dot ok'; txt.textContent='Motor Python listo (Pyodide · CPython '+pyodide.runPython('import sys; sys.version.split()[0]')+')';
  }catch(err){ dot.className='dot err'; txt.textContent='No se pudo cargar Python: '+(err.message||err); }
}
main();