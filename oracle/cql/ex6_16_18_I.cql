# Examples 6.16-6.18: presented instances I, I' and candidate transforms.
instance I = literal : S {
  generators
    e : Emp
    d : Dept
  equations
    e.wrk.name = Admin
    leq(e.sal, d.sec.sal) = true
  options
    completion_precedence = "x v w u d1 d2 d3 e1 e2 e3 e4 e5 e6 e7 gen1000 gen1001 gen1002 gen1003 gen1004 gen1005 gen1006 gen1007 gen1008 gen1009 gen1010 gen1011 gen1012 gen1013 gen1014 gen1015 gen1016 gen1017 gen1018 gen1019 gen1020 gen1021 gen1022 gen1023 gen1024 gen1025 gen1026 gen1027 gen1028 gen1029 gen1030 gen1031 gen1032 gen1033 gen1034 gen1035 gen1036 gen1037 gen1038 gen1039 gen1040 gen1041 gen1042 gen1043 gen1044 gen1045 gen1046 gen1047 gen1048 gen1049 gen1050 gen1051 gen1052 gen1053 gen1054 gen1055 gen1056 gen1057 gen1058 gen1059 gen1060 gen1061 gen1062 gen1063 gen1064 gen1065 gen1066 gen1067 gen1068 gen1069 gen1070 gen1071 gen1072 gen1073 gen1074 gen1075 gen1076 gen1077 gen1078 gen1079 gen1080 gen1081 gen1082 gen1083 gen1084 gen1085 gen1086 gen1087 gen1088 gen1089 gen1090 gen1091 gen1092 gen1093 gen1094 gen1095 gen1096 gen1097 gen1098 gen1099 Gauss Noether Einstein Turing Newton Euclid Hypatia HR Admin IT 100 150 200 250 300 400 true false last sal name col diff emp_last dept_name mgr wrk sec f g on bel leq plus neg times eq cat and or not"
}
instance I2 = literal : S {
  generators
    ep : Emp
  equations
    ep.wrk.name = Admin
    leq(ep.sal, ep.wrk.sec.sal) = true
  options
    completion_precedence = "x v w u d1 d2 d3 e1 e2 e3 e4 e5 e6 e7 gen1000 gen1001 gen1002 gen1003 gen1004 gen1005 gen1006 gen1007 gen1008 gen1009 gen1010 gen1011 gen1012 gen1013 gen1014 gen1015 gen1016 gen1017 gen1018 gen1019 gen1020 gen1021 gen1022 gen1023 gen1024 gen1025 gen1026 gen1027 gen1028 gen1029 gen1030 gen1031 gen1032 gen1033 gen1034 gen1035 gen1036 gen1037 gen1038 gen1039 gen1040 gen1041 gen1042 gen1043 gen1044 gen1045 gen1046 gen1047 gen1048 gen1049 gen1050 gen1051 gen1052 gen1053 gen1054 gen1055 gen1056 gen1057 gen1058 gen1059 gen1060 gen1061 gen1062 gen1063 gen1064 gen1065 gen1066 gen1067 gen1068 gen1069 gen1070 gen1071 gen1072 gen1073 gen1074 gen1075 gen1076 gen1077 gen1078 gen1079 gen1080 gen1081 gen1082 gen1083 gen1084 gen1085 gen1086 gen1087 gen1088 gen1089 gen1090 gen1091 gen1092 gen1093 gen1094 gen1095 gen1096 gen1097 gen1098 gen1099 Gauss Noether Einstein Turing Newton Euclid Hypatia HR Admin IT 100 150 200 250 300 400 true false last sal name col diff emp_last dept_name mgr wrk sec f g on bel leq plus neg times eq cat and or not"
}
transform t_dsec = literal : I2 -> I {
  generators
    ep -> d.sec
}
transform t_dsecws = literal : I2 -> I {
  generators
    ep -> d.sec.wrk.sec
}
transform t_wsws = literal : I2 -> I {
  generators
    ep -> e.wrk.sec.wrk.sec
}
transform t_e = literal : I2 -> I {
  generators
    ep -> e
}
transform t_ws = literal : I2 -> I {
  generators
    ep -> e.wrk.sec
}
