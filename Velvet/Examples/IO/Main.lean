import Velvet.Examples.IO.Cat
import Velvet.Examples.IO.HttpServer
import Velvet.Examples.IO.KvServer
import Velvet.Examples.IO.StaticFileServer

/-!
# Executable CLI for Verified Velvet IO Examples (`lake exe io-demo`)

Compiles all four verified IO programs (`cat`, `http`, `kv`, `static`) into a native binary
with `Ghost` traces erased.

## Example Payloads

```bash
# 1. Verified cat
lake exe io-demo cat docs/IO.md

# 2. Verified HTTP server
lake exe io-demo http 8080
  curl -i http://127.0.0.1:8080/
  curl -i http://127.0.0.1:8080/hello
  curl -i http://127.0.0.1:8080/nope
  printf 'GET /\xff\xfe HTTP/1.1\r\n\r\n' | nc 127.0.0.1 8080

# 3. Verified static file server (tcp.sum sys)
lake exe io-demo static ./docs 8081
  curl -i http://127.0.0.1:8081/IO.md
  curl -i --path-as-is http://127.0.0.1:8081/../README.md
  curl -i http://127.0.0.1:8081/missing.txt

# 4. Verified stateful KV server
lake exe io-demo kv 8082
  printf 'SET lang lean4\n' | nc 127.0.0.1 8082
  printf 'GET lang\n'       | nc 127.0.0.1 8082
  printf 'SET lang velvet\n' | nc 127.0.0.1 8082
  printf 'GET lang\n'       | nc 127.0.0.1 8082
  printf 'DEL lang\n'       | nc 127.0.0.1 8082
  printf 'GET lang\n'       | nc 127.0.0.1 8082
  printf 'PING\n'           | nc 127.0.0.1 8082
```
-/

open Velvet.Examples.IO

private def httpHints (port : UInt16) : String :=
  String.intercalate "\n" [
    "Try in another terminal:",
    s!"  curl -i http://127.0.0.1:{port}/                  # 200 OK (hello velvet!)",
    s!"  curl -i http://127.0.0.1:{port}/hello             # 200 OK (hi)",
    s!"  curl -i http://127.0.0.1:{port}/nope              # 404 Not Found",
    s!"  printf 'GET /\\xff\\xfe HTTP/1.1\\r\\n\\r\\n' | nc 127.0.0.1 {port}  # 400 Bad Request"
  ]

private def kvHints (port : UInt16) : String :=
  String.intercalate "\n" [
    "Try in another terminal:",
    s!"  printf 'SET lang lean4\\n'  | nc 127.0.0.1 {port}   # OK",
    s!"  printf 'GET lang\\n'        | nc 127.0.0.1 {port}   # VALUE lean4",
    s!"  printf 'SET lang velvet\\n' | nc 127.0.0.1 {port}   # OK",
    s!"  printf 'GET lang\\n'        | nc 127.0.0.1 {port}   # VALUE velvet",
    s!"  printf 'DEL lang\\n'        | nc 127.0.0.1 {port}   # OK",
    s!"  printf 'GET lang\\n'        | nc 127.0.0.1 {port}   # NOT_FOUND",
    s!"  printf 'PING\\n'            | nc 127.0.0.1 {port}   # ERR"
  ]

private def staticHints (root : String) (port : UInt16) : String :=
  String.intercalate "\n" [
    s!"Serving files from {root}. Try in another terminal:",
    s!"  curl -i http://127.0.0.1:{port}/IO.md                     # 200 OK (if root=./docs)",
    s!"  curl -i --path-as-is http://127.0.0.1:{port}/../README.md # 400 Bad Request (blocked)",
    s!"  curl -i http://127.0.0.1:{port}/missing.txt               # 404 Not Found"
  ]

private def usage : String :=
  String.intercalate "\n" [
    "Usage: lake exe io-demo <command> [args...]",
    "",
    "Commands:",
    "  cat <path>                                Print file to stdout (verified Cat)",
    "  http [port=8080] [fuel]                   Start verified HTTP server (unbounded if no fuel)",
    "  kv [port=8082] [fuel=100000]              Start verified stateful KV server",
    "  static [root=./docs] [port=8081] [fuel=100000]",
    "                                            Start verified multi-interface static file server",
    "",
    "Quick tries:",
    "  lake exe io-demo cat docs/IO.md",
    "  lake exe io-demo http 8080",
    "  lake exe io-demo static ./docs 8081",
    "  lake exe io-demo kv 8082"
  ]

private def parsePort (s : String) : Option UInt16 := do
  let n ← s.toNat?
  if n ≤ UInt16.size - 1 then some (UInt16.ofNat n) else none

def main (args : List String) : IO UInt32 := do
  match args with
  | ["cat", path] =>
      Cat.mainCat path
  | ["http"] =>
      IO.eprintln (httpHints 8080); HttpServer.serveHttp 8080; pure 0
  | ["http", portStr] =>
      match parsePort portStr with
      | some port => IO.eprintln (httpHints port); HttpServer.serveHttp port; pure 0
      | none => IO.eprintln s!"invalid port: {portStr}\n\n{usage}"; pure 1
  | ["http", portStr, fuelStr] =>
      match parsePort portStr, fuelStr.toNat? with
      | some port, some fuel => IO.eprintln (httpHints port); HttpServer.serveHttpFuel port fuel; pure 0
      | _, _ => IO.eprintln s!"invalid port/fuel: {portStr} {fuelStr}\n\n{usage}"; pure 1
  | ["kv"] =>
      IO.eprintln (kvHints 8082); KvServer.serveKv 8082; pure 0
  | ["kv", portStr] =>
      match parsePort portStr with
      | some port => IO.eprintln (kvHints port); KvServer.serveKv port; pure 0
      | none => IO.eprintln s!"invalid port: {portStr}\n\n{usage}"; pure 1
  | ["kv", portStr, fuelStr] =>
      match parsePort portStr, fuelStr.toNat? with
      | some port, some fuel => IO.eprintln (kvHints port); KvServer.serveKv port fuel; pure 0
      | _, _ => IO.eprintln s!"invalid port/fuel: {portStr} {fuelStr}\n\n{usage}"; pure 1
  | ["static"] =>
      IO.eprintln (staticHints "./docs" 8081); StaticFileServer.serveStatic "./docs" 8081; pure 0
  | ["static", root] =>
      IO.eprintln (staticHints root 8081); StaticFileServer.serveStatic root 8081; pure 0
  | ["static", root, portStr] =>
      match parsePort portStr with
      | some port => IO.eprintln (staticHints root port); StaticFileServer.serveStatic root port; pure 0
      | none => IO.eprintln s!"invalid port: {portStr}\n\n{usage}"; pure 1
  | ["static", root, portStr, fuelStr] =>
      match parsePort portStr, fuelStr.toNat? with
      | some port, some fuel => IO.eprintln (staticHints root port); StaticFileServer.serveStatic root port fuel; pure 0
      | _, _ => IO.eprintln s!"invalid port/fuel: {portStr} {fuelStr}\n\n{usage}"; pure 1
  | ["-h"] | ["--help"] | ["help"] =>
      IO.println usage; pure 0
  | _ =>
      IO.eprintln usage; pure 1
