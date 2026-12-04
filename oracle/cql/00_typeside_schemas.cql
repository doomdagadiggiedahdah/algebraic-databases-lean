# Shared prelude for the oracle encodings of "Algebraic Databases" (arXiv 1602.03501v3).
# Concatenated in front of each example file by oracle/run.sh.
#
# Typeside: the paper's Type (Example 4.24, Fig. 2) has sorts Int, Bool, Str and
# operations 0,1,+,x,-(neg),<=, T,F,not,and,or, eps,(.),eq. We encode it as a CQL
# "java" typeside: the sorts are java types and the operations are evaluated by
# JavaScript on ground values; on terms containing labelled nulls (Skolems such as
# Hypatia's salary x) they stay symbolic. This is NOT the free theory of Fig. 2:
# CQL only knows the equations it can evaluate on constants, plus the instance's own
# equations; it does not know the ordered-ring axioms (transitivity etc.) symbolically.
options
  prover = completion
  # J has a labelled null x with (150 <= x) = true, so its type algebra has equations.
  require_consistency = false

typeside Ty = literal {
  external_types
    Int  -> "java.lang.Integer"
    Str  -> "java.lang.String"
    Bool -> "java.lang.Boolean"
  external_parsers
    Int  -> "x => java.lang.Integer.parseInt(x)"
    Str  -> "x => x"
    Bool -> "x => java.lang.Boolean.parseBoolean(x)"
  external_functions
    plus  : Int, Int -> Int   = "(x, y) => (x + y) | 0"
    times : Int, Int -> Int   = "(x, y) => (x * y) | 0"
    neg   : Int -> Int        = "x => (-x) | 0"
    leq   : Int, Int -> Bool  = "(x, y) => x <= y"
    eq    : Str, Str -> Bool  = "(x, y) => x.equals(y)"
    cat   : Str, Str -> Str   = "(x, y) => x.concat(y)"
    and   : Bool, Bool -> Bool = "(x, y) => x && y"
    or    : Bool, Bool -> Bool = "(x, y) => x || y"
    not   : Bool -> Bool      = "x => !x"
}

# Example 5.8, Fig. 3 / diagram (23): schema S.
schema S = literal : Ty {
  entities
    Emp Dept
  foreign_keys
    mgr : Emp -> Emp
    wrk : Emp -> Dept
    sec : Dept -> Emp
  path_equations
    Emp.mgr.mgr = Emp.mgr
    Emp.mgr.wrk = Emp.wrk
    Dept.sec.wrk = Dept
  attributes
    last : Emp -> Str
    sal  : Emp -> Int
    name : Dept -> Str
  observation_equations
    forall e:Emp. leq(e.sal, e.mgr.sal) = true
}

# Example 5.13, diagram (25): schema T = S + entity QR, edges f, g, two observation eqs (26).
schema T = literal : Ty {
  imports
    S
  entities
    QR
  foreign_keys
    f : QR -> Emp
    g : QR -> Dept
  observation_equations
    forall q:QR. leq(q.f.sal, q.g.sec.sal) = true
    forall q:QR. q.f.wrk.name = Admin
}

# Example 5.13: the inclusion G : S -> T.
mapping G = literal : S -> T {
  entity Emp -> Emp
  foreign_keys
    mgr -> mgr
    wrk -> wrk
  attributes
    last -> last
    sal -> sal
  entity Dept -> Dept
  foreign_keys
    sec -> sec
  attributes
    name -> name
}

# Example 5.14: schema R, one entity A with three attributes, no equations.
schema R = literal : Ty {
  entities
    A
  attributes
    diff      : A -> Int
    emp_last  : A -> Str
    dept_name : A -> Str
}

# Example 5.14: F : R -> T, A |-> QR,
#   diff |-> g.sec.sal - f.sal   (footnote 3: x - y means x + (-y))
#   emp_last |-> f.last,  dept_name |-> g.name
mapping F = literal : R -> T {
  entity A -> QR
  attributes
    diff      -> lambda q. plus(q.g.sec.sal, neg(q.f.sal))
    emp_last  -> lambda q. q.f.last
    dept_name -> lambda q. q.g.name
}

# Example 6.3, Fig. 4: the S-instance J. Presentation (27): generators e1..e7, d1..d3 and
# the labelled null x : Int (Hypatia's salary), one equation per table cell.
instance J = literal : S {
  generators
    e1 e2 e3 e4 e5 e6 e7 : Emp
    d1 d2 d3 : Dept
    x : Int
  equations
    e1.last = Gauss    e1.wrk = d3  e1.mgr = e1  e1.sal = 250
    e2.last = Noether  e2.wrk = d2  e2.mgr = e4  e2.sal = 200
    e3.last = Einstein e3.wrk = d1  e3.mgr = e3  e3.sal = 300
    e4.last = Turing   e4.wrk = d2  e4.mgr = e4  e4.sal = 400
    e5.last = Newton   e5.wrk = d3  e5.mgr = e1  e5.sal = 100
    e6.last = Euclid   e6.wrk = d2  e6.mgr = e7  e6.sal = 150
    e7.last = Hypatia  e7.wrk = d2  e7.mgr = e7  e7.sal = x
    d1.name = HR     d1.sec = e3
    d2.name = Admin  d2.sec = e6
    d3.name = IT     d3.sec = e5
  options
    # LPO precedence for Knuth-Bendix completion, lowest first: generators (incl. the genNNNN
    # names CQL invents inside pi/sigma) < constants < attributes < fks < functions. Names absent
    # from a theory are skipped. Java literals (true, 250, ...) cannot be listed and need not be.
    completion_precedence = "x v w u d1 d2 d3 e1 e2 e3 e4 e5 e6 e7 gen1000 gen1001 gen1002 gen1003 gen1004 gen1005 gen1006 gen1007 gen1008 gen1009 gen1010 gen1011 gen1012 gen1013 gen1014 gen1015 gen1016 gen1017 gen1018 gen1019 gen1020 gen1021 gen1022 gen1023 gen1024 gen1025 gen1026 gen1027 gen1028 gen1029 gen1030 gen1031 gen1032 gen1033 gen1034 gen1035 gen1036 gen1037 gen1038 gen1039 gen1040 gen1041 gen1042 gen1043 gen1044 gen1045 gen1046 gen1047 gen1048 gen1049 gen1050 gen1051 gen1052 gen1053 gen1054 gen1055 gen1056 gen1057 gen1058 gen1059 gen1060 gen1061 gen1062 gen1063 gen1064 gen1065 gen1066 gen1067 gen1068 gen1069 gen1070 gen1071 gen1072 gen1073 gen1074 gen1075 gen1076 gen1077 gen1078 gen1079 gen1080 gen1081 gen1082 gen1083 gen1084 gen1085 gen1086 gen1087 gen1088 gen1089 gen1090 gen1091 gen1092 gen1093 gen1094 gen1095 gen1096 gen1097 gen1098 gen1099 Gauss Noether Einstein Turing Newton Euclid Hypatia HR Admin IT 100 150 200 250 300 400 true false last sal name col diff emp_last dept_name mgr wrk sec f g on bel leq plus neg times eq cat and or not"
}
