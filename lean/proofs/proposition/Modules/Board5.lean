import GridCountCore

namespace Board5
open RookGraph

def rows : List (Fin 17 × Bool) := [(3,false),(2,false),(1,false),(0,false),(0,true),(1,true),(2,true),(3,true),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(16,false),(15,false),(14,false),(13,false),(12,false),(13,true),(14,true),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,false),(3,false),(4,true),(3,true),(2,true),(1,true),(0,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(13,false),(14,false),(15,false),(16,false),(16,true),(15,true),(14,true),(13,true)]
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

def t57 : Table := [(([],[15]),1)]
def ops57 := ((false,0) : Bool × ℕ) :: ops58
theorem ok57 : Verified ops57 t57 := Verified.more ok58 (by decide +kernel)

def t56 : Table := [(([],[]),1)]
def ops56 := ((true,15) : Bool × ℕ) :: ops57
theorem ok56 : Verified ops56 t56 := Verified.more ok57 (by decide +kernel)

def t55 : Table := [(([1],[]),1)]
def ops55 := ((true,0) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0),
  (([1, 1, 1],[1, 1, 1]),0),
  (([1, 1, 1, 1],[1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1],[1, 1, 1, 1, 1]),0)]
def ops54 := ((false,0) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0),
  (([3, 3, 3, 3],[1, 1, 1]),0),
  (([3, 3, 3, 3, 3],[1, 1, 1, 1]),0)]
def ops53 := ((true,1) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0),
  (([3, 3, 3, 3],[3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3],[3, 3, 3, 3, 3]),0)]
def ops52 := ((false,0) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12),
  (([7, 7, 7, 7],[3, 3, 3]),0),
  (([7, 7, 7, 7, 7],[3, 3, 3, 3]),0)]
def ops51 := ((true,3) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([],[]),0),
  (([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36),
  (([7, 7, 7, 7],[7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7],[7, 7, 7, 7, 7]),0)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([15],[]),1),
  (([15, 15],[7]),14),
  (([15, 15, 15],[7, 7]),72),
  (([15, 15, 15, 15],[7, 7, 7]),144),
  (([15, 15, 15, 15, 15],[7, 7, 7, 7]),0)]
def ops49 := ((true,7) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),0),
  (([15],[15]),1),
  (([15, 15],[15, 15]),28),
  (([15, 15, 15],[15, 15, 15]),216),
  (([15, 15, 15, 15],[15, 15, 15, 15]),576),
  (([15, 15, 15, 15, 15],[15, 15, 15, 15, 15]),0)]
def ops48 := ((false,0) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([31],[]),1),
  (([31, 31],[15]),30),
  (([31, 31, 31],[15, 15]),300),
  (([31, 31, 31, 31],[15, 15, 15]),1440),
  (([31, 31, 31, 31, 31],[15, 15, 15, 15]),2880)]
def ops47 := ((true,15) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([31],[31]),1),
  (([31, 31],[31, 31]),60),
  (([31, 31, 31],[31, 31, 31]),900),
  (([31, 31, 31, 31],[31, 31, 31, 31]),5760),
  (([31, 31, 31, 31, 31],[31, 31, 31, 31, 31]),14400)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([62],[]),1),
  (([62, 62],[31]),60),
  (([62, 62, 62],[31, 31]),900),
  (([62, 62, 62, 62],[31, 31, 31]),5760),
  (([62, 62, 62, 62, 62],[31, 31, 31, 31]),14400)]
def ops45 := ((true,31) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),1),
  (([62],[62]),60),
  (([62, 62],[62, 62]),900),
  (([62, 62, 62],[62, 62, 62]),5760),
  (([62, 62, 62, 62],[62, 62, 62, 62]),14400)]
def ops44 := ((false,62) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([125],[]),1),
  (([125, 125],[62]),120),
  (([125, 125, 125],[62, 62]),2700),
  (([125, 125, 125, 125],[62, 62, 62]),23040),
  (([125, 125, 125, 125, 125],[62, 62, 62, 62]),72000)]
def ops43 := ((true,0) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([125],[125]),1),
  (([125, 125],[125, 125]),240),
  (([125, 125, 125],[125, 125, 125]),8100),
  (([125, 125, 125, 125],[125, 125, 125, 125]),92160),
  (([125, 125, 125, 125, 125],[125, 125, 125, 125, 125]),360000)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([250],[]),1),
  (([250, 250],[125]),240),
  (([250, 250, 250],[125, 125]),8100),
  (([250, 250, 250, 250],[125, 125, 125]),92160),
  (([250, 250, 250, 250, 250],[125, 125, 125, 125]),360000)]
def ops41 := ((true,125) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),1),
  (([250],[250]),240),
  (([250, 250],[250, 250]),8100),
  (([250, 250, 250],[250, 250, 250]),92160),
  (([250, 250, 250, 250],[250, 250, 250, 250]),360000)]
def ops40 := ((false,250) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([501],[]),1),
  (([501, 501],[250]),480),
  (([501, 501, 501],[250, 250]),24300),
  (([501, 501, 501, 501],[250, 250, 250]),368640),
  (([501, 501, 501, 501, 501],[250, 250, 250, 250]),1800000)]
def ops39 := ((true,0) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([501],[501]),1),
  (([501, 501],[501, 501]),960),
  (([501, 501, 501],[501, 501, 501]),72900),
  (([501, 501, 501, 501],[501, 501, 501, 501]),1474560),
  (([501, 501, 501, 501, 501],[501, 501, 501, 501, 501]),9000000)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([1002],[]),1),
  (([1002, 1002],[501]),960),
  (([1002, 1002, 1002],[501, 501]),72900),
  (([1002, 1002, 1002, 1002],[501, 501, 501]),1474560),
  (([1002, 1002, 1002, 1002, 1002],[501, 501, 501, 501]),9000000)]
def ops37 := ((true,501) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),1),
  (([1002],[1002]),960),
  (([1002, 1002],[1002, 1002]),72900),
  (([1002, 1002, 1002],[1002, 1002, 1002]),1474560),
  (([1002, 1002, 1002, 1002],[1002, 1002, 1002, 1002]),9000000)]
def ops36 := ((false,1002) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([2005],[]),1),
  (([2005, 2005],[1002]),1920),
  (([2005, 2005, 2005],[1002, 1002]),218700),
  (([2005, 2005, 2005, 2005],[1002, 1002, 1002]),5898240),
  (([2005, 2005, 2005, 2005, 2005],[1002, 1002, 1002, 1002]),45000000)]
def ops35 := ((true,0) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([2005],[2005]),1),
  (([2005, 2005],[2005, 2005]),3840),
  (([2005, 2005, 2005],[2005, 2005, 2005]),656100),
  (([2005, 2005, 2005, 2005],[2005, 2005, 2005, 2005]),23592960),
  (([2005, 2005, 2005, 2005, 2005],[2005, 2005, 2005, 2005, 2005]),225000000)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([4010],[]),1),
  (([4010, 4010],[2005]),3840),
  (([4010, 4010, 4010],[2005, 2005]),656100),
  (([4010, 4010, 4010, 4010],[2005, 2005, 2005]),23592960),
  (([4010, 4010, 4010, 4010, 4010],[2005, 2005, 2005, 2005]),225000000)]
def ops33 := ((true,2005) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([4010],[4010]),3840),
  (([4010, 4010],[4010, 4010]),656100),
  (([4010, 4010, 4010],[4010, 4010, 4010]),23592960),
  (([4010, 4010, 4010, 4010],[4010, 4010, 4010, 4010]),225000000)]
def ops32 := ((false,4010) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([8021],[]),1),
  (([8021, 8021],[4010]),7680),
  (([8021, 8021, 8021],[4010, 4010]),1968300),
  (([8021, 8021, 8021, 8021],[4010, 4010, 4010]),94371840),
  (([8021, 8021, 8021, 8021, 8021],[4010, 4010, 4010, 4010]),1125000000)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([8021],[8021]),1),
  (([8021, 8021],[8021, 8021]),15360),
  (([8021, 8021, 8021],[8021, 8021, 8021]),5904900),
  (([8021, 8021, 8021, 8021],[8021, 8021, 8021, 8021]),377487360),
  (([8021, 8021, 8021, 8021, 8021],[8021, 8021, 8021, 8021, 8021]),5625000000)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([16042],[]),1),
  (([16042, 16042],[8021]),15360),
  (([16042, 16042, 16042],[8021, 8021]),5904900),
  (([16042, 16042, 16042, 16042],[8021, 8021, 8021]),377487360),
  (([16042, 16042, 16042, 16042, 16042],[8021, 8021, 8021, 8021]),5625000000)]
def ops29 := ((true,8021) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([],[]),1),
  (([16042],[16042]),15360),
  (([16042, 16042],[16042, 16042]),5904900),
  (([16042, 16042, 16042],[16042, 16042, 16042]),377487360),
  (([16042, 16042, 16042, 16042],[16042, 16042, 16042, 16042]),5625000000)]
def ops28 := ((false,16042) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([32085],[]),1),
  (([32085, 32085],[16042]),30720),
  (([32085, 32085, 32085],[16042, 16042]),17714700),
  (([32085, 32085, 32085, 32085],[16042, 16042, 16042]),1509949440),
  (([32085, 32085, 32085, 32085, 32085],[16042, 16042, 16042, 16042]),28125000000)]
def ops27 := ((true,0) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([32085],[32085]),1),
  (([32085, 32085],[32085, 32085]),61440),
  (([32085, 32085, 32085],[32085, 32085, 32085]),53144100),
  (([32085, 32085, 32085, 32085],[32085, 32085, 32085, 32085]),6039797760),
  (([32085, 32085, 32085, 32085, 32085],[32085, 32085, 32085, 32085, 32085]),140625000000)]
def ops26 := ((false,0) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([64170],[]),1),
  (([64170, 64170],[32085]),61440),
  (([64170, 64170, 64170],[32085, 32085]),53144100),
  (([64170, 64170, 64170, 64170],[32085, 32085, 32085]),6039797760),
  (([64170, 64170, 64170, 64170, 64170],[32085, 32085, 32085, 32085]),140625000000)]
def ops25 := ((true,32085) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([],[]),1),
  (([64170],[64170]),61440),
  (([64170, 64170],[64170, 64170]),53144100),
  (([64170, 64170, 64170],[64170, 64170, 64170]),6039797760),
  (([64170, 64170, 64170, 64170],[64170, 64170, 64170, 64170]),140625000000)]
def ops24 := ((false,64170) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([128341],[]),1),
  (([128341, 128341],[64170]),122880),
  (([128341, 128341, 128341],[64170, 64170]),159432300),
  (([128341, 128341, 128341, 128341],[64170, 64170, 64170]),24159191040),
  (([128341, 128341, 128341, 128341, 128341],[64170, 64170, 64170, 64170]),703125000000)]
def ops23 := ((true,0) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([128341],[128341]),1),
  (([128341, 128341],[128341, 128341]),245760),
  (([128341, 128341, 128341],[128341, 128341, 128341]),478296900),
  (([128341, 128341, 128341, 128341],[128341, 128341, 128341, 128341]),96636764160),
  (([128341, 128341, 128341, 128341, 128341],[128341, 128341, 128341, 128341, 128341]),3515625000000)]
def ops22 := ((false,0) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([256682],[]),1),
  (([256682, 256682],[128341]),245760),
  (([256682, 256682, 256682],[128341, 128341]),478296900),
  (([256682, 256682, 256682, 256682],[128341, 128341, 128341]),96636764160),
  (([256682, 256682, 256682, 256682, 256682],[128341, 128341, 128341, 128341]),3515625000000)]
def ops21 := ((true,128341) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([],[]),1),
  (([256682],[256682]),245760),
  (([256682, 256682],[256682, 256682]),478296900),
  (([256682, 256682, 256682],[256682, 256682, 256682]),96636764160),
  (([256682, 256682, 256682, 256682],[256682, 256682, 256682, 256682]),3515625000000)]
def ops20 := ((false,256682) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([513365],[]),1),
  (([513365, 513365],[256682]),491520),
  (([513365, 513365, 513365],[256682, 256682]),1434890700),
  (([513365, 513365, 513365, 513365],[256682, 256682, 256682]),386547056640),
  (([513365, 513365, 513365, 513365, 513365],[256682, 256682, 256682, 256682]),17578125000000)]
def ops19 := ((true,0) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([513365],[513365]),1),
  (([513365, 513365],[513365, 513365]),983040),
  (([513365, 513365, 513365],[513365, 513365, 513365]),4304672100),
  (([513365, 513365, 513365, 513365],[513365, 513365, 513365, 513365]),1546188226560),
  (([513365, 513365, 513365, 513365, 513365],[513365, 513365, 513365, 513365, 513365]),87890625000000)]
def ops18 := ((false,0) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([1026730],[]),1),
  (([1026730, 1026730],[513365]),983040),
  (([1026730, 1026730, 1026730],[513365, 513365]),4304672100),
  (([1026730, 1026730, 1026730, 1026730],[513365, 513365, 513365]),1546188226560),
  (([1026730, 1026730, 1026730, 1026730, 1026730],[513365, 513365, 513365, 513365]),87890625000000)]
def ops17 := ((true,513365) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([1026730],[1026731]),983041),
  (([1026730, 1026730],[1026731, 1026731]),4306638180),
  (([1026730, 1026730, 1026730],[1026731, 1026731, 1026731]),1559102242860),
  (([1026730, 1026730, 1026730, 1026730],[1026731, 1026731, 1026731, 1026731]),94075377906240)]
def ops16 := ((false,1026730) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([2053460],[]),983041),
  (([2053460, 2053460],[1026731]),4306638180),
  (([2053460, 2053460, 2053460],[1026731, 1026731]),1559102242860),
  (([2053460, 2053460, 2053460, 2053460],[1026731, 1026731, 1026731]),94075377906240)]
def ops15 := ((true,1026731) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([2053460],[2053463]),4307621221),
  (([2053460, 2053460],[2053463, 2053463]),1567715519220),
  (([2053460, 2053460, 2053460],[2053463, 2053463, 2053463]),98752684634820)]
def ops14 := ((false,2053460) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([4106920],[]),4307621221),
  (([4106920, 4106920],[2053463]),1567715519220),
  (([4106920, 4106920, 4106920],[2053463, 2053463]),98752684634820)]
def ops13 := ((true,2053463) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([4106920],[4106927]),1572023140441),
  (([4106920, 4106920],[4106927, 4106927]),101888115673260)]
def ops12 := ((false,4106920) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([8213840],[]),1572023140441),
  (([8213840, 8213840],[4106927]),101888115673260)]
def ops11 := ((true,4106927) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([8213840],[8213855]),103460138813701)]
def ops10 := ((false,8213840) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([16427680],[]),103460138813701)]
def ops9 := ((true,8213855) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([],[]),103460138813701)]
def ops8 := ((false,16427680) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([],[1]),103460138813701)]
def ops7 := ((false,0) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([],[]),103460138813701)]
def ops6 := ((true,1) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([],[3]),103460138813701)]
def ops5 := ((false,0) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),103460138813701)]
def ops4 := ((true,3) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[7]),103460138813701)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),103460138813701)]
def ops2 := ((true,7) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[15]),103460138813701)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),103460138813701)]
def ops0 := ((true,15) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board5
