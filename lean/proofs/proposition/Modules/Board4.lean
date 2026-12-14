import GridCountCore

namespace Board4
open RookGraph

def rows : List (Fin 17 × Bool) := [(2,false),(1,false),(0,false),(0,true),(1,true),(2,true),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(12,true),(16,false),(15,false),(14,false),(13,false),(14,true),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,false),(3,true),(2,true),(1,true),(0,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(12,true),(13,false),(14,false),(15,false),(16,false),(16,true),(15,true),(14,true)]
def t64 := finalTable
def ops64 : List (Bool × ℕ) := []
theorem ok64 : Verified ops64 t64 := .done

def t63 : Table := [(([],[1]),1)]
def ops63 := ((false,0) : Bool × ℕ) :: ops64
theorem ok63 : Verified ops63 t63 := Verified.more ok64 (by decide +kernel)

def t62 : Table := [(([],[]),1)]
def ops62 := ((true,1) : Bool × ℕ) :: ops63
theorem ok62 : Verified ops62 t62 := Verified.more ok63 (by decide +kernel)

def t61 : Table := [(([],[3]),1)]
def ops61 := ((false,0) : Bool × ℕ) :: ops62
theorem ok61 : Verified ops61 t61 := Verified.more ok62 (by decide +kernel)

def t60 : Table := [(([],[]),1)]
def ops60 := ((true,3) : Bool × ℕ) :: ops61
theorem ok60 : Verified ops60 t60 := Verified.more ok61 (by decide +kernel)

def t59 : Table := [(([],[7]),1)]
def ops59 := ((false,0) : Bool × ℕ) :: ops60
theorem ok59 : Verified ops59 t59 := Verified.more ok60 (by decide +kernel)

def t58 : Table := [(([],[]),1)]
def ops58 := ((true,7) : Bool × ℕ) :: ops59
theorem ok58 : Verified ops58 t58 := Verified.more ok59 (by decide +kernel)

def t57 : Table := [(([1],[]),1)]
def ops57 := ((true,0) : Bool × ℕ) :: ops58
theorem ok57 : Verified ops57 t57 := Verified.more ok58 (by decide +kernel)

def t56 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0),
  (([1, 1, 1],[1, 1, 1]),0),
  (([1, 1, 1, 1],[1, 1, 1, 1]),0)]
def ops56 := ((false,0) : Bool × ℕ) :: ops57
theorem ok56 : Verified ops56 t56 := Verified.more ok57 (by decide +kernel)

def t55 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0),
  (([3, 3, 3, 3],[1, 1, 1]),0)]
def ops55 := ((true,1) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0),
  (([3, 3, 3, 3],[3, 3, 3, 3]),0)]
def ops54 := ((false,0) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12),
  (([7, 7, 7, 7],[3, 3, 3]),0)]
def ops53 := ((true,3) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),0),
  (([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36),
  (([7, 7, 7, 7],[7, 7, 7, 7]),0)]
def ops52 := ((false,0) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([15],[]),1),
  (([15, 15],[7]),14),
  (([15, 15, 15],[7, 7]),72),
  (([15, 15, 15, 15],[7, 7, 7]),144)]
def ops51 := ((true,7) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([15],[15]),1),
  (([15, 15],[15, 15]),28),
  (([15, 15, 15],[15, 15, 15]),216),
  (([15, 15, 15, 15],[15, 15, 15, 15]),576)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([30],[]),1),
  (([30, 30],[15]),28),
  (([30, 30, 30],[15, 15]),216),
  (([30, 30, 30, 30],[15, 15, 15]),576)]
def ops49 := ((true,15) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),1),
  (([30],[30]),28),
  (([30, 30],[30, 30]),216),
  (([30, 30, 30],[30, 30, 30]),576)]
def ops48 := ((false,30) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([61],[]),1),
  (([61, 61],[30]),56),
  (([61, 61, 61],[30, 30]),648),
  (([61, 61, 61, 61],[30, 30, 30]),2304)]
def ops47 := ((true,0) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([61],[61]),1),
  (([61, 61],[61, 61]),112),
  (([61, 61, 61],[61, 61, 61]),1944),
  (([61, 61, 61, 61],[61, 61, 61, 61]),9216)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([122],[]),1),
  (([122, 122],[61]),112),
  (([122, 122, 122],[61, 61]),1944),
  (([122, 122, 122, 122],[61, 61, 61]),9216)]
def ops45 := ((true,61) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),1),
  (([122],[122]),112),
  (([122, 122],[122, 122]),1944),
  (([122, 122, 122],[122, 122, 122]),9216)]
def ops44 := ((false,122) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([245],[]),1),
  (([245, 245],[122]),224),
  (([245, 245, 245],[122, 122]),5832),
  (([245, 245, 245, 245],[122, 122, 122]),36864)]
def ops43 := ((true,0) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([245],[245]),1),
  (([245, 245],[245, 245]),448),
  (([245, 245, 245],[245, 245, 245]),17496),
  (([245, 245, 245, 245],[245, 245, 245, 245]),147456)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([490],[]),1),
  (([490, 490],[245]),448),
  (([490, 490, 490],[245, 245]),17496),
  (([490, 490, 490, 490],[245, 245, 245]),147456)]
def ops41 := ((true,245) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),1),
  (([490],[490]),448),
  (([490, 490],[490, 490]),17496),
  (([490, 490, 490],[490, 490, 490]),147456)]
def ops40 := ((false,490) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([981],[]),1),
  (([981, 981],[490]),896),
  (([981, 981, 981],[490, 490]),52488),
  (([981, 981, 981, 981],[490, 490, 490]),589824)]
def ops39 := ((true,0) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([981],[981]),1),
  (([981, 981],[981, 981]),1792),
  (([981, 981, 981],[981, 981, 981]),157464),
  (([981, 981, 981, 981],[981, 981, 981, 981]),2359296)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([1962],[]),1),
  (([1962, 1962],[981]),1792),
  (([1962, 1962, 1962],[981, 981]),157464),
  (([1962, 1962, 1962, 1962],[981, 981, 981]),2359296)]
def ops37 := ((true,981) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),1),
  (([1962],[1962]),1792),
  (([1962, 1962],[1962, 1962]),157464),
  (([1962, 1962, 1962],[1962, 1962, 1962]),2359296)]
def ops36 := ((false,1962) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([3925],[]),1),
  (([3925, 3925],[1962]),3584),
  (([3925, 3925, 3925],[1962, 1962]),472392),
  (([3925, 3925, 3925, 3925],[1962, 1962, 1962]),9437184)]
def ops35 := ((true,0) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([3925],[3925]),1),
  (([3925, 3925],[3925, 3925]),7168),
  (([3925, 3925, 3925],[3925, 3925, 3925]),1417176),
  (([3925, 3925, 3925, 3925],[3925, 3925, 3925, 3925]),37748736)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([7850],[]),1),
  (([7850, 7850],[3925]),7168),
  (([7850, 7850, 7850],[3925, 3925]),1417176),
  (([7850, 7850, 7850, 7850],[3925, 3925, 3925]),37748736)]
def ops33 := ((true,3925) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([7850],[7850]),7168),
  (([7850, 7850],[7850, 7850]),1417176),
  (([7850, 7850, 7850],[7850, 7850, 7850]),37748736)]
def ops32 := ((false,7850) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([15701],[]),1),
  (([15701, 15701],[7850]),14336),
  (([15701, 15701, 15701],[7850, 7850]),4251528),
  (([15701, 15701, 15701, 15701],[7850, 7850, 7850]),150994944)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([15701],[15701]),1),
  (([15701, 15701],[15701, 15701]),28672),
  (([15701, 15701, 15701],[15701, 15701, 15701]),12754584),
  (([15701, 15701, 15701, 15701],[15701, 15701, 15701, 15701]),603979776)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([31402],[]),1),
  (([31402, 31402],[15701]),28672),
  (([31402, 31402, 31402],[15701, 15701]),12754584),
  (([31402, 31402, 31402, 31402],[15701, 15701, 15701]),603979776)]
def ops29 := ((true,15701) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([],[]),1),
  (([31402],[31402]),28672),
  (([31402, 31402],[31402, 31402]),12754584),
  (([31402, 31402, 31402],[31402, 31402, 31402]),603979776)]
def ops28 := ((false,31402) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([62805],[]),1),
  (([62805, 62805],[31402]),57344),
  (([62805, 62805, 62805],[31402, 31402]),38263752),
  (([62805, 62805, 62805, 62805],[31402, 31402, 31402]),2415919104)]
def ops27 := ((true,0) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([62805],[62805]),1),
  (([62805, 62805],[62805, 62805]),114688),
  (([62805, 62805, 62805],[62805, 62805, 62805]),114791256),
  (([62805, 62805, 62805, 62805],[62805, 62805, 62805, 62805]),9663676416)]
def ops26 := ((false,0) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([125610],[]),1),
  (([125610, 125610],[62805]),114688),
  (([125610, 125610, 125610],[62805, 62805]),114791256),
  (([125610, 125610, 125610, 125610],[62805, 62805, 62805]),9663676416)]
def ops25 := ((true,62805) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([],[]),1),
  (([125610],[125610]),114688),
  (([125610, 125610],[125610, 125610]),114791256),
  (([125610, 125610, 125610],[125610, 125610, 125610]),9663676416)]
def ops24 := ((false,125610) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([251221],[]),1),
  (([251221, 251221],[125610]),229376),
  (([251221, 251221, 251221],[125610, 125610]),344373768),
  (([251221, 251221, 251221, 251221],[125610, 125610, 125610]),38654705664)]
def ops23 := ((true,0) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([251221],[251221]),1),
  (([251221, 251221],[251221, 251221]),458752),
  (([251221, 251221, 251221],[251221, 251221, 251221]),1033121304),
  (([251221, 251221, 251221, 251221],[251221, 251221, 251221, 251221]),154618822656)]
def ops22 := ((false,0) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([502442],[]),1),
  (([502442, 502442],[251221]),458752),
  (([502442, 502442, 502442],[251221, 251221]),1033121304),
  (([502442, 502442, 502442, 502442],[251221, 251221, 251221]),154618822656)]
def ops21 := ((true,251221) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([],[]),1),
  (([502442],[502442]),458752),
  (([502442, 502442],[502442, 502442]),1033121304),
  (([502442, 502442, 502442],[502442, 502442, 502442]),154618822656)]
def ops20 := ((false,502442) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([1004885],[]),1),
  (([1004885, 1004885],[502442]),917504),
  (([1004885, 1004885, 1004885],[502442, 502442]),3099363912),
  (([1004885, 1004885, 1004885, 1004885],[502442, 502442, 502442]),618475290624)]
def ops19 := ((true,0) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([1004885],[1004885]),1),
  (([1004885, 1004885],[1004885, 1004885]),1835008),
  (([1004885, 1004885, 1004885],[1004885, 1004885, 1004885]),9298091736),
  (([1004885, 1004885, 1004885, 1004885],[1004885, 1004885, 1004885, 1004885]),2473901162496)]
def ops18 := ((false,0) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([2009770],[]),1),
  (([2009770, 2009770],[1004885]),1835008),
  (([2009770, 2009770, 2009770],[1004885, 1004885]),9298091736),
  (([2009770, 2009770, 2009770, 2009770],[1004885, 1004885, 1004885]),2473901162496)]
def ops17 := ((true,1004885) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([],[]),1),
  (([2009770],[2009770]),1835008),
  (([2009770, 2009770],[2009770, 2009770]),9298091736),
  (([2009770, 2009770, 2009770],[2009770, 2009770, 2009770]),2473901162496)]
def ops16 := ((false,2009770) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([4019541],[]),1),
  (([4019541, 4019541],[2009770]),3670016),
  (([4019541, 4019541, 4019541],[2009770, 2009770]),27894275208),
  (([4019541, 4019541, 4019541, 4019541],[2009770, 2009770, 2009770]),9895604649984)]
def ops15 := ((true,0) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([4019541],[4019541]),1),
  (([4019541, 4019541],[4019541, 4019541]),7340032),
  (([4019541, 4019541, 4019541],[4019541, 4019541, 4019541]),83682825624),
  (([4019541, 4019541, 4019541, 4019541],[4019541, 4019541, 4019541, 4019541]),39582418599936)]
def ops14 := ((false,0) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([8039082],[]),1),
  (([8039082, 8039082],[4019541]),7340032),
  (([8039082, 8039082, 8039082],[4019541, 4019541]),83682825624),
  (([8039082, 8039082, 8039082, 8039082],[4019541, 4019541, 4019541]),39582418599936)]
def ops13 := ((true,4019541) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([8039082],[8039083]),7340033),
  (([8039082, 8039082],[8039083, 8039083]),83697505688),
  (([8039082, 8039082, 8039082],[8039083, 8039083, 8039083]),39833467076808)]
def ops12 := ((false,8039082) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([16078164],[]),7340033),
  (([16078164, 16078164],[8039083]),83697505688),
  (([16078164, 16078164, 16078164],[8039083, 8039083]),39833467076808)]
def ops11 := ((true,8039083) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([16078164],[16078167]),83704845721),
  (([16078164, 16078164],[16078167, 16078167]),40000862088184)]
def ops10 := ((false,16078164) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([32156328],[]),83704845721),
  (([32156328, 32156328],[16078167]),40000862088184)]
def ops9 := ((true,16078167) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([32156328],[32156335]),40084566933905)]
def ops8 := ((false,32156328) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([64312656],[]),40084566933905)]
def ops7 := ((true,32156335) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([],[]),40084566933905)]
def ops6 := ((false,64312656) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([],[1]),40084566933905)]
def ops5 := ((false,0) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),40084566933905)]
def ops4 := ((true,1) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[3]),40084566933905)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),40084566933905)]
def ops2 := ((true,3) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[7]),40084566933905)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),40084566933905)]
def ops0 := ((true,7) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board4
