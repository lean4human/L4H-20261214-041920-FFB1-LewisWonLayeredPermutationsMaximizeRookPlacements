import GridCountCore

namespace Board3
open RookGraph

def rows : List (Fin 17 × Bool) := [(1,false),(0,false),(0,true),(1,true),(2,true),(3,false),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(12,true),(13,false),(13,true),(16,false),(15,false),(14,false),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,true),(1,true),(0,true),(3,false),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(12,true),(13,false),(13,true),(14,false),(15,false),(16,false),(16,true),(15,true)]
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

def t59 : Table := [(([1],[]),1)]
def ops59 := ((true,0) : Bool × ℕ) :: ops60
theorem ok59 : Verified ops59 t59 := Verified.more ok60 (by decide +kernel)

def t58 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0),
  (([1, 1, 1],[1, 1, 1]),0)]
def ops58 := ((false,0) : Bool × ℕ) :: ops59
theorem ok58 : Verified ops58 t58 := Verified.more ok59 (by decide +kernel)

def t57 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0)]
def ops57 := ((true,1) : Bool × ℕ) :: ops58
theorem ok57 : Verified ops57 t57 := Verified.more ok58 (by decide +kernel)

def t56 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0)]
def ops56 := ((false,0) : Bool × ℕ) :: ops57
theorem ok56 : Verified ops56 t56 := Verified.more ok57 (by decide +kernel)

def t55 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12)]
def ops55 := ((true,3) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36)]
def ops54 := ((false,0) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([14],[]),1),
  (([14, 14],[7]),12),
  (([14, 14, 14],[7, 7]),36)]
def ops53 := ((true,7) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),1),
  (([14],[14]),12),
  (([14, 14],[14, 14]),36)]
def ops52 := ((false,14) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([29],[]),1),
  (([29, 29],[14]),24),
  (([29, 29, 29],[14, 14]),108)]
def ops51 := ((true,0) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([29],[29]),1),
  (([29, 29],[29, 29]),48),
  (([29, 29, 29],[29, 29, 29]),324)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([58],[]),1),
  (([58, 58],[29]),48),
  (([58, 58, 58],[29, 29]),324)]
def ops49 := ((true,29) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),1),
  (([58],[58]),48),
  (([58, 58],[58, 58]),324)]
def ops48 := ((false,58) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([117],[]),1),
  (([117, 117],[58]),96),
  (([117, 117, 117],[58, 58]),972)]
def ops47 := ((true,0) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([117],[117]),1),
  (([117, 117],[117, 117]),192),
  (([117, 117, 117],[117, 117, 117]),2916)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([234],[]),1),
  (([234, 234],[117]),192),
  (([234, 234, 234],[117, 117]),2916)]
def ops45 := ((true,117) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),1),
  (([234],[234]),192),
  (([234, 234],[234, 234]),2916)]
def ops44 := ((false,234) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([469],[]),1),
  (([469, 469],[234]),384),
  (([469, 469, 469],[234, 234]),8748)]
def ops43 := ((true,0) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([469],[469]),1),
  (([469, 469],[469, 469]),768),
  (([469, 469, 469],[469, 469, 469]),26244)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([938],[]),1),
  (([938, 938],[469]),768),
  (([938, 938, 938],[469, 469]),26244)]
def ops41 := ((true,469) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),1),
  (([938],[938]),768),
  (([938, 938],[938, 938]),26244)]
def ops40 := ((false,938) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([1877],[]),1),
  (([1877, 1877],[938]),1536),
  (([1877, 1877, 1877],[938, 938]),78732)]
def ops39 := ((true,0) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([1877],[1877]),1),
  (([1877, 1877],[1877, 1877]),3072),
  (([1877, 1877, 1877],[1877, 1877, 1877]),236196)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([3754],[]),1),
  (([3754, 3754],[1877]),3072),
  (([3754, 3754, 3754],[1877, 1877]),236196)]
def ops37 := ((true,1877) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),1),
  (([3754],[3754]),3072),
  (([3754, 3754],[3754, 3754]),236196)]
def ops36 := ((false,3754) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([7509],[]),1),
  (([7509, 7509],[3754]),6144),
  (([7509, 7509, 7509],[3754, 3754]),708588)]
def ops35 := ((true,0) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([7509],[7509]),1),
  (([7509, 7509],[7509, 7509]),12288),
  (([7509, 7509, 7509],[7509, 7509, 7509]),2125764)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([15018],[]),1),
  (([15018, 15018],[7509]),12288),
  (([15018, 15018, 15018],[7509, 7509]),2125764)]
def ops33 := ((true,7509) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([15018],[15018]),12288),
  (([15018, 15018],[15018, 15018]),2125764)]
def ops32 := ((false,15018) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([30037],[]),1),
  (([30037, 30037],[15018]),24576),
  (([30037, 30037, 30037],[15018, 15018]),6377292)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([30037],[30037]),1),
  (([30037, 30037],[30037, 30037]),49152),
  (([30037, 30037, 30037],[30037, 30037, 30037]),19131876)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([60074],[]),1),
  (([60074, 60074],[30037]),49152),
  (([60074, 60074, 60074],[30037, 30037]),19131876)]
def ops29 := ((true,30037) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([],[]),1),
  (([60074],[60074]),49152),
  (([60074, 60074],[60074, 60074]),19131876)]
def ops28 := ((false,60074) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([120149],[]),1),
  (([120149, 120149],[60074]),98304),
  (([120149, 120149, 120149],[60074, 60074]),57395628)]
def ops27 := ((true,0) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([120149],[120149]),1),
  (([120149, 120149],[120149, 120149]),196608),
  (([120149, 120149, 120149],[120149, 120149, 120149]),172186884)]
def ops26 := ((false,0) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([240298],[]),1),
  (([240298, 240298],[120149]),196608),
  (([240298, 240298, 240298],[120149, 120149]),172186884)]
def ops25 := ((true,120149) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([],[]),1),
  (([240298],[240298]),196608),
  (([240298, 240298],[240298, 240298]),172186884)]
def ops24 := ((false,240298) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([480597],[]),1),
  (([480597, 480597],[240298]),393216),
  (([480597, 480597, 480597],[240298, 240298]),516560652)]
def ops23 := ((true,0) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([480597],[480597]),1),
  (([480597, 480597],[480597, 480597]),786432),
  (([480597, 480597, 480597],[480597, 480597, 480597]),1549681956)]
def ops22 := ((false,0) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([961194],[]),1),
  (([961194, 961194],[480597]),786432),
  (([961194, 961194, 961194],[480597, 480597]),1549681956)]
def ops21 := ((true,480597) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([],[]),1),
  (([961194],[961194]),786432),
  (([961194, 961194],[961194, 961194]),1549681956)]
def ops20 := ((false,961194) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([1922389],[]),1),
  (([1922389, 1922389],[961194]),1572864),
  (([1922389, 1922389, 1922389],[961194, 961194]),4649045868)]
def ops19 := ((true,0) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([1922389],[1922389]),1),
  (([1922389, 1922389],[1922389, 1922389]),3145728),
  (([1922389, 1922389, 1922389],[1922389, 1922389, 1922389]),13947137604)]
def ops18 := ((false,0) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([3844778],[]),1),
  (([3844778, 3844778],[1922389]),3145728),
  (([3844778, 3844778, 3844778],[1922389, 1922389]),13947137604)]
def ops17 := ((true,1922389) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([],[]),1),
  (([3844778],[3844778]),3145728),
  (([3844778, 3844778],[3844778, 3844778]),13947137604)]
def ops16 := ((false,3844778) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([7689557],[]),1),
  (([7689557, 7689557],[3844778]),6291456),
  (([7689557, 7689557, 7689557],[3844778, 3844778]),41841412812)]
def ops15 := ((true,0) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([7689557],[7689557]),1),
  (([7689557, 7689557],[7689557, 7689557]),12582912),
  (([7689557, 7689557, 7689557],[7689557, 7689557, 7689557]),125524238436)]
def ops14 := ((false,0) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([15379114],[]),1),
  (([15379114, 15379114],[7689557]),12582912),
  (([15379114, 15379114, 15379114],[7689557, 7689557]),125524238436)]
def ops13 := ((true,7689557) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([],[]),1),
  (([15379114],[15379114]),12582912),
  (([15379114, 15379114],[15379114, 15379114]),125524238436)]
def ops12 := ((false,15379114) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([30758229],[]),1),
  (([30758229, 30758229],[15379114]),25165824),
  (([30758229, 30758229, 30758229],[15379114, 15379114]),376572715308)]
def ops11 := ((true,0) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([30758229],[30758229]),1),
  (([30758229, 30758229],[30758229, 30758229]),50331648),
  (([30758229, 30758229, 30758229],[30758229, 30758229, 30758229]),1129718145924)]
def ops10 := ((false,0) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([61516458],[]),1),
  (([61516458, 61516458],[30758229]),50331648),
  (([61516458, 61516458, 61516458],[30758229, 30758229]),1129718145924)]
def ops9 := ((true,30758229) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([61516458],[61516459]),50331649),
  (([61516458, 61516458],[61516459, 61516459]),1129818809220)]
def ops8 := ((false,61516458) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([123032916],[]),50331649),
  (([123032916, 123032916],[61516459]),1129818809220)]
def ops7 := ((true,61516459) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([123032916],[123032919]),1129869140869)]
def ops6 := ((false,123032916) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([246065832],[]),1129869140869)]
def ops5 := ((true,123032919) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),1129869140869)]
def ops4 := ((false,246065832) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[1]),1129869140869)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),1129869140869)]
def ops2 := ((true,1) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[3]),1129869140869)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),1129869140869)]
def ops0 := ((true,3) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board3
