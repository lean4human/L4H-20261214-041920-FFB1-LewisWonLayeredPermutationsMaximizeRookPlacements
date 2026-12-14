import GridCountCore

namespace Board2
open RookGraph

def rows : List (Fin 17 × Bool) := [(0,false),(0,true),(1,true),(2,false),(2,true),(3,false),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(12,true),(13,false),(13,true),(14,false),(14,true),(16,false),(15,false),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,true),(0,true),(2,false),(2,true),(3,false),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(11,true),(12,false),(12,true),(13,false),(13,true),(14,false),(14,true),(15,false),(16,false),(16,true)]
def t64 := finalTable
def ops64 : List (Bool × ℕ) := []
theorem ok64 : Verified ops64 t64 := .done

def t63 : Table := [(([],[1]),1)]
def ops63 := ((false,0) : Bool × ℕ) :: ops64
theorem ok63 : Verified ops63 t63 := Verified.more ok64 (by decide +kernel)

def t62 : Table := [(([],[]),1)]
def ops62 := ((true,1) : Bool × ℕ) :: ops63
theorem ok62 : Verified ops62 t62 := Verified.more ok63 (by decide +kernel)

def t61 : Table := [(([1],[]),1)]
def ops61 := ((true,0) : Bool × ℕ) :: ops62
theorem ok61 : Verified ops61 t61 := Verified.more ok62 (by decide +kernel)

def t60 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0)]
def ops60 := ((false,0) : Bool × ℕ) :: ops61
theorem ok60 : Verified ops60 t60 := Verified.more ok61 (by decide +kernel)

def t59 : Table := [(([3],[]),1),
  (([3, 3],[1]),2)]
def ops59 := ((true,1) : Bool × ℕ) :: ops60
theorem ok59 : Verified ops59 t59 := Verified.more ok60 (by decide +kernel)

def t58 : Table := [(([3],[3]),1),
  (([3, 3],[3, 3]),4)]
def ops58 := ((false,0) : Bool × ℕ) :: ops59
theorem ok58 : Verified ops58 t58 := Verified.more ok59 (by decide +kernel)

def t57 : Table := [(([6],[]),1),
  (([6, 6],[3]),4)]
def ops57 := ((true,3) : Bool × ℕ) :: ops58
theorem ok57 : Verified ops57 t57 := Verified.more ok58 (by decide +kernel)

def t56 : Table := [(([],[]),1),
  (([6],[6]),4)]
def ops56 := ((false,6) : Bool × ℕ) :: ops57
theorem ok56 : Verified ops56 t56 := Verified.more ok57 (by decide +kernel)

def t55 : Table := [(([13],[]),1),
  (([13, 13],[6]),8)]
def ops55 := ((true,0) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([13],[13]),1),
  (([13, 13],[13, 13]),16)]
def ops54 := ((false,0) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([26],[]),1),
  (([26, 26],[13]),16)]
def ops53 := ((true,13) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),1),
  (([26],[26]),16)]
def ops52 := ((false,26) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([53],[]),1),
  (([53, 53],[26]),32)]
def ops51 := ((true,0) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([53],[53]),1),
  (([53, 53],[53, 53]),64)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([106],[]),1),
  (([106, 106],[53]),64)]
def ops49 := ((true,53) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),1),
  (([106],[106]),64)]
def ops48 := ((false,106) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([213],[]),1),
  (([213, 213],[106]),128)]
def ops47 := ((true,0) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([213],[213]),1),
  (([213, 213],[213, 213]),256)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([426],[]),1),
  (([426, 426],[213]),256)]
def ops45 := ((true,213) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),1),
  (([426],[426]),256)]
def ops44 := ((false,426) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([853],[]),1),
  (([853, 853],[426]),512)]
def ops43 := ((true,0) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([853],[853]),1),
  (([853, 853],[853, 853]),1024)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([1706],[]),1),
  (([1706, 1706],[853]),1024)]
def ops41 := ((true,853) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),1),
  (([1706],[1706]),1024)]
def ops40 := ((false,1706) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([3413],[]),1),
  (([3413, 3413],[1706]),2048)]
def ops39 := ((true,0) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([3413],[3413]),1),
  (([3413, 3413],[3413, 3413]),4096)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([6826],[]),1),
  (([6826, 6826],[3413]),4096)]
def ops37 := ((true,3413) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),1),
  (([6826],[6826]),4096)]
def ops36 := ((false,6826) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([13653],[]),1),
  (([13653, 13653],[6826]),8192)]
def ops35 := ((true,0) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([13653],[13653]),1),
  (([13653, 13653],[13653, 13653]),16384)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([27306],[]),1),
  (([27306, 27306],[13653]),16384)]
def ops33 := ((true,13653) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([27306],[27306]),16384)]
def ops32 := ((false,27306) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([54613],[]),1),
  (([54613, 54613],[27306]),32768)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([54613],[54613]),1),
  (([54613, 54613],[54613, 54613]),65536)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([109226],[]),1),
  (([109226, 109226],[54613]),65536)]
def ops29 := ((true,54613) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([],[]),1),
  (([109226],[109226]),65536)]
def ops28 := ((false,109226) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([218453],[]),1),
  (([218453, 218453],[109226]),131072)]
def ops27 := ((true,0) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([218453],[218453]),1),
  (([218453, 218453],[218453, 218453]),262144)]
def ops26 := ((false,0) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([436906],[]),1),
  (([436906, 436906],[218453]),262144)]
def ops25 := ((true,218453) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([],[]),1),
  (([436906],[436906]),262144)]
def ops24 := ((false,436906) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([873813],[]),1),
  (([873813, 873813],[436906]),524288)]
def ops23 := ((true,0) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([873813],[873813]),1),
  (([873813, 873813],[873813, 873813]),1048576)]
def ops22 := ((false,0) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([1747626],[]),1),
  (([1747626, 1747626],[873813]),1048576)]
def ops21 := ((true,873813) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([],[]),1),
  (([1747626],[1747626]),1048576)]
def ops20 := ((false,1747626) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([3495253],[]),1),
  (([3495253, 3495253],[1747626]),2097152)]
def ops19 := ((true,0) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([3495253],[3495253]),1),
  (([3495253, 3495253],[3495253, 3495253]),4194304)]
def ops18 := ((false,0) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([6990506],[]),1),
  (([6990506, 6990506],[3495253]),4194304)]
def ops17 := ((true,3495253) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([],[]),1),
  (([6990506],[6990506]),4194304)]
def ops16 := ((false,6990506) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([13981013],[]),1),
  (([13981013, 13981013],[6990506]),8388608)]
def ops15 := ((true,0) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([13981013],[13981013]),1),
  (([13981013, 13981013],[13981013, 13981013]),16777216)]
def ops14 := ((false,0) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([27962026],[]),1),
  (([27962026, 27962026],[13981013]),16777216)]
def ops13 := ((true,13981013) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([],[]),1),
  (([27962026],[27962026]),16777216)]
def ops12 := ((false,27962026) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([55924053],[]),1),
  (([55924053, 55924053],[27962026]),33554432)]
def ops11 := ((true,0) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([55924053],[55924053]),1),
  (([55924053, 55924053],[55924053, 55924053]),67108864)]
def ops10 := ((false,0) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([111848106],[]),1),
  (([111848106, 111848106],[55924053]),67108864)]
def ops9 := ((true,55924053) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([],[]),1),
  (([111848106],[111848106]),67108864)]
def ops8 := ((false,111848106) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([223696213],[]),1),
  (([223696213, 223696213],[111848106]),134217728)]
def ops7 := ((true,0) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([223696213],[223696213]),1),
  (([223696213, 223696213],[223696213, 223696213]),268435456)]
def ops6 := ((false,0) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([447392426],[]),1),
  (([447392426, 447392426],[223696213]),268435456)]
def ops5 := ((true,223696213) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([447392426],[447392427]),268435457)]
def ops4 := ((false,447392426) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([894784852],[]),268435457)]
def ops3 := ((true,447392427) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),268435457)]
def ops2 := ((false,894784852) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[1]),268435457)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),268435457)]
def ops0 := ((true,1) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board2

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

namespace Board6
open RookGraph

def rows : List (Fin 17 × Bool) := [(4,false),(3,false),(2,false),(1,false),(0,false),(0,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(16,false),(15,false),(14,false),(13,false),(12,false),(11,false),(12,true),(13,true),(14,true),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,false),(3,false),(4,false),(5,true),(4,true),(3,true),(2,true),(1,true),(0,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(10,true),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(16,true),(15,true),(14,true),(13,true),(12,true)]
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

def t55 : Table := [(([],[31]),1)]
def ops55 := ((false,0) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([],[]),1)]
def ops54 := ((true,31) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([1],[]),1)]
def ops53 := ((true,0) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0),
  (([1, 1, 1],[1, 1, 1]),0),
  (([1, 1, 1, 1],[1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1],[1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1]),0)]
def ops52 := ((false,0) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0),
  (([3, 3, 3, 3],[1, 1, 1]),0),
  (([3, 3, 3, 3, 3],[1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1]),0)]
def ops51 := ((true,1) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0),
  (([3, 3, 3, 3],[3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3],[3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3]),0)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12),
  (([7, 7, 7, 7],[3, 3, 3]),0),
  (([7, 7, 7, 7, 7],[3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3]),0)]
def ops49 := ((true,3) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),0),
  (([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36),
  (([7, 7, 7, 7],[7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7],[7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7]),0)]
def ops48 := ((false,0) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([15],[]),1),
  (([15, 15],[7]),14),
  (([15, 15, 15],[7, 7]),72),
  (([15, 15, 15, 15],[7, 7, 7]),144),
  (([15, 15, 15, 15, 15],[7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7]),0)]
def ops47 := ((true,7) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([],[]),0),
  (([15],[15]),1),
  (([15, 15],[15, 15]),28),
  (([15, 15, 15],[15, 15, 15]),216),
  (([15, 15, 15, 15],[15, 15, 15, 15]),576),
  (([15, 15, 15, 15, 15],[15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15]),0)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([31],[]),1),
  (([31, 31],[15]),30),
  (([31, 31, 31],[15, 15]),300),
  (([31, 31, 31, 31],[15, 15, 15]),1440),
  (([31, 31, 31, 31, 31],[15, 15, 15, 15]),2880),
  (([31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15]),0)]
def ops45 := ((true,15) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),0),
  (([31],[31]),1),
  (([31, 31],[31, 31]),60),
  (([31, 31, 31],[31, 31, 31]),900),
  (([31, 31, 31, 31],[31, 31, 31, 31]),5760),
  (([31, 31, 31, 31, 31],[31, 31, 31, 31, 31]),14400),
  (([31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31]),0)]
def ops44 := ((false,0) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([63],[]),1),
  (([63, 63],[31]),62),
  (([63, 63, 63],[31, 31]),1080),
  (([63, 63, 63, 63],[31, 31, 31]),9360),
  (([63, 63, 63, 63, 63],[31, 31, 31, 31]),43200),
  (([63, 63, 63, 63, 63, 63],[31, 31, 31, 31, 31]),86400)]
def ops43 := ((true,31) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([63],[63]),1),
  (([63, 63],[63, 63]),124),
  (([63, 63, 63],[63, 63, 63]),3240),
  (([63, 63, 63, 63],[63, 63, 63, 63]),37440),
  (([63, 63, 63, 63, 63],[63, 63, 63, 63, 63]),216000),
  (([63, 63, 63, 63, 63, 63],[63, 63, 63, 63, 63, 63]),518400)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([126],[]),1),
  (([126, 126],[63]),124),
  (([126, 126, 126],[63, 63]),3240),
  (([126, 126, 126, 126],[63, 63, 63]),37440),
  (([126, 126, 126, 126, 126],[63, 63, 63, 63]),216000),
  (([126, 126, 126, 126, 126, 126],[63, 63, 63, 63, 63]),518400)]
def ops41 := ((true,63) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),1),
  (([126],[126]),124),
  (([126, 126],[126, 126]),3240),
  (([126, 126, 126],[126, 126, 126]),37440),
  (([126, 126, 126, 126],[126, 126, 126, 126]),216000),
  (([126, 126, 126, 126, 126],[126, 126, 126, 126, 126]),518400)]
def ops40 := ((false,126) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([253],[]),1),
  (([253, 253],[126]),248),
  (([253, 253, 253],[126, 126]),9720),
  (([253, 253, 253, 253],[126, 126, 126]),149760),
  (([253, 253, 253, 253, 253],[126, 126, 126, 126]),1080000),
  (([253, 253, 253, 253, 253, 253],[126, 126, 126, 126, 126]),3110400)]
def ops39 := ((true,0) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([253],[253]),1),
  (([253, 253],[253, 253]),496),
  (([253, 253, 253],[253, 253, 253]),29160),
  (([253, 253, 253, 253],[253, 253, 253, 253]),599040),
  (([253, 253, 253, 253, 253],[253, 253, 253, 253, 253]),5400000),
  (([253, 253, 253, 253, 253, 253],[253, 253, 253, 253, 253, 253]),18662400)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([506],[]),1),
  (([506, 506],[253]),496),
  (([506, 506, 506],[253, 253]),29160),
  (([506, 506, 506, 506],[253, 253, 253]),599040),
  (([506, 506, 506, 506, 506],[253, 253, 253, 253]),5400000),
  (([506, 506, 506, 506, 506, 506],[253, 253, 253, 253, 253]),18662400)]
def ops37 := ((true,253) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),1),
  (([506],[506]),496),
  (([506, 506],[506, 506]),29160),
  (([506, 506, 506],[506, 506, 506]),599040),
  (([506, 506, 506, 506],[506, 506, 506, 506]),5400000),
  (([506, 506, 506, 506, 506],[506, 506, 506, 506, 506]),18662400)]
def ops36 := ((false,506) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([1013],[]),1),
  (([1013, 1013],[506]),992),
  (([1013, 1013, 1013],[506, 506]),87480),
  (([1013, 1013, 1013, 1013],[506, 506, 506]),2396160),
  (([1013, 1013, 1013, 1013, 1013],[506, 506, 506, 506]),27000000),
  (([1013, 1013, 1013, 1013, 1013, 1013],[506, 506, 506, 506, 506]),111974400)]
def ops35 := ((true,0) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([1013],[1013]),1),
  (([1013, 1013],[1013, 1013]),1984),
  (([1013, 1013, 1013],[1013, 1013, 1013]),262440),
  (([1013, 1013, 1013, 1013],[1013, 1013, 1013, 1013]),9584640),
  (([1013, 1013, 1013, 1013, 1013],[1013, 1013, 1013, 1013, 1013]),135000000),
  (([1013, 1013, 1013, 1013, 1013, 1013],[1013, 1013, 1013, 1013, 1013, 1013]),671846400)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([2026],[]),1),
  (([2026, 2026],[1013]),1984),
  (([2026, 2026, 2026],[1013, 1013]),262440),
  (([2026, 2026, 2026, 2026],[1013, 1013, 1013]),9584640),
  (([2026, 2026, 2026, 2026, 2026],[1013, 1013, 1013, 1013]),135000000),
  (([2026, 2026, 2026, 2026, 2026, 2026],[1013, 1013, 1013, 1013, 1013]),671846400)]
def ops33 := ((true,1013) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([2026],[2026]),1984),
  (([2026, 2026],[2026, 2026]),262440),
  (([2026, 2026, 2026],[2026, 2026, 2026]),9584640),
  (([2026, 2026, 2026, 2026],[2026, 2026, 2026, 2026]),135000000),
  (([2026, 2026, 2026, 2026, 2026],[2026, 2026, 2026, 2026, 2026]),671846400)]
def ops32 := ((false,2026) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([4053],[]),1),
  (([4053, 4053],[2026]),3968),
  (([4053, 4053, 4053],[2026, 2026]),787320),
  (([4053, 4053, 4053, 4053],[2026, 2026, 2026]),38338560),
  (([4053, 4053, 4053, 4053, 4053],[2026, 2026, 2026, 2026]),675000000),
  (([4053, 4053, 4053, 4053, 4053, 4053],[2026, 2026, 2026, 2026, 2026]),4031078400)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([4053],[4053]),1),
  (([4053, 4053],[4053, 4053]),7936),
  (([4053, 4053, 4053],[4053, 4053, 4053]),2361960),
  (([4053, 4053, 4053, 4053],[4053, 4053, 4053, 4053]),153354240),
  (([4053, 4053, 4053, 4053, 4053],[4053, 4053, 4053, 4053, 4053]),3375000000),
  (([4053, 4053, 4053, 4053, 4053, 4053],[4053, 4053, 4053, 4053, 4053, 4053]),24186470400)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([8106],[]),1),
  (([8106, 8106],[4053]),7936),
  (([8106, 8106, 8106],[4053, 4053]),2361960),
  (([8106, 8106, 8106, 8106],[4053, 4053, 4053]),153354240),
  (([8106, 8106, 8106, 8106, 8106],[4053, 4053, 4053, 4053]),3375000000),
  (([8106, 8106, 8106, 8106, 8106, 8106],[4053, 4053, 4053, 4053, 4053]),24186470400)]
def ops29 := ((true,4053) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([],[]),1),
  (([8106],[8106]),7936),
  (([8106, 8106],[8106, 8106]),2361960),
  (([8106, 8106, 8106],[8106, 8106, 8106]),153354240),
  (([8106, 8106, 8106, 8106],[8106, 8106, 8106, 8106]),3375000000),
  (([8106, 8106, 8106, 8106, 8106],[8106, 8106, 8106, 8106, 8106]),24186470400)]
def ops28 := ((false,8106) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([16213],[]),1),
  (([16213, 16213],[8106]),15872),
  (([16213, 16213, 16213],[8106, 8106]),7085880),
  (([16213, 16213, 16213, 16213],[8106, 8106, 8106]),613416960),
  (([16213, 16213, 16213, 16213, 16213],[8106, 8106, 8106, 8106]),16875000000),
  (([16213, 16213, 16213, 16213, 16213, 16213],[8106, 8106, 8106, 8106, 8106]),145118822400)]
def ops27 := ((true,0) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([16213],[16213]),1),
  (([16213, 16213],[16213, 16213]),31744),
  (([16213, 16213, 16213],[16213, 16213, 16213]),21257640),
  (([16213, 16213, 16213, 16213],[16213, 16213, 16213, 16213]),2453667840),
  (([16213, 16213, 16213, 16213, 16213],[16213, 16213, 16213, 16213, 16213]),84375000000),
  (([16213, 16213, 16213, 16213, 16213, 16213],[16213, 16213, 16213, 16213, 16213, 16213]),870712934400)]
def ops26 := ((false,0) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([32426],[]),1),
  (([32426, 32426],[16213]),31744),
  (([32426, 32426, 32426],[16213, 16213]),21257640),
  (([32426, 32426, 32426, 32426],[16213, 16213, 16213]),2453667840),
  (([32426, 32426, 32426, 32426, 32426],[16213, 16213, 16213, 16213]),84375000000),
  (([32426, 32426, 32426, 32426, 32426, 32426],[16213, 16213, 16213, 16213, 16213]),870712934400)]
def ops25 := ((true,16213) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([],[]),1),
  (([32426],[32426]),31744),
  (([32426, 32426],[32426, 32426]),21257640),
  (([32426, 32426, 32426],[32426, 32426, 32426]),2453667840),
  (([32426, 32426, 32426, 32426],[32426, 32426, 32426, 32426]),84375000000),
  (([32426, 32426, 32426, 32426, 32426],[32426, 32426, 32426, 32426, 32426]),870712934400)]
def ops24 := ((false,32426) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([64853],[]),1),
  (([64853, 64853],[32426]),63488),
  (([64853, 64853, 64853],[32426, 32426]),63772920),
  (([64853, 64853, 64853, 64853],[32426, 32426, 32426]),9814671360),
  (([64853, 64853, 64853, 64853, 64853],[32426, 32426, 32426, 32426]),421875000000),
  (([64853, 64853, 64853, 64853, 64853, 64853],[32426, 32426, 32426, 32426, 32426]),5224277606400)]
def ops23 := ((true,0) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([64853],[64853]),1),
  (([64853, 64853],[64853, 64853]),126976),
  (([64853, 64853, 64853],[64853, 64853, 64853]),191318760),
  (([64853, 64853, 64853, 64853],[64853, 64853, 64853, 64853]),39258685440),
  (([64853, 64853, 64853, 64853, 64853],[64853, 64853, 64853, 64853, 64853]),2109375000000),
  (([64853, 64853, 64853, 64853, 64853, 64853],[64853, 64853, 64853, 64853, 64853, 64853]),31345665638400)]
def ops22 := ((false,0) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([129706],[]),1),
  (([129706, 129706],[64853]),126976),
  (([129706, 129706, 129706],[64853, 64853]),191318760),
  (([129706, 129706, 129706, 129706],[64853, 64853, 64853]),39258685440),
  (([129706, 129706, 129706, 129706, 129706],[64853, 64853, 64853, 64853]),2109375000000),
  (([129706, 129706, 129706, 129706, 129706, 129706],[64853, 64853, 64853, 64853, 64853]),31345665638400)]
def ops21 := ((true,64853) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([129706],[129707]),126977),
  (([129706, 129706],[129707, 129707]),191572712),
  (([129706, 129706, 129706],[129707, 129707, 129707]),39832641720),
  (([129706, 129706, 129706, 129706],[129707, 129707, 129707, 129707]),2266409741760),
  (([129706, 129706, 129706, 129706, 129706],[129707, 129707, 129707, 129707, 129707]),41892540638400)]
def ops20 := ((false,129706) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([259412],[]),126977),
  (([259412, 259412],[129707]),191572712),
  (([259412, 259412, 259412],[129707, 129707]),39832641720),
  (([259412, 259412, 259412, 259412],[129707, 129707, 129707]),2266409741760),
  (([259412, 259412, 259412, 259412, 259412],[129707, 129707, 129707, 129707]),41892540638400)]
def ops19 := ((true,129707) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([259412],[259415]),191699689),
  (([259412, 259412],[259415, 259415]),40215787144),
  (([259412, 259412, 259412],[259415, 259415, 259415]),2385907666920),
  (([259412, 259412, 259412, 259412],[259415, 259415, 259415, 259415]),50958179605440)]
def ops18 := ((false,259412) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([518824],[]),191699689),
  (([518824, 518824],[259415]),40215787144),
  (([518824, 518824, 518824],[259415, 259415]),2385907666920),
  (([518824, 518824, 518824, 518824],[259415, 259415, 259415]),50958179605440)]
def ops17 := ((true,259415) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([518824],[518831]),40407486833),
  (([518824, 518824],[518831, 518831]),2466339241208),
  (([518824, 518824, 518824],[518831, 518831, 518831]),58115902606200)]
def ops16 := ((false,518824) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([1037648],[]),40407486833),
  (([1037648, 1037648],[518831]),2466339241208),
  (([1037648, 1037648, 1037648],[518831, 518831]),58115902606200)]
def ops15 := ((true,518831) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([1037648],[1037663]),2506746728041),
  (([1037648, 1037648],[1037663, 1037663]),63048581088616)]
def ops14 := ((false,1037648) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([2075296],[]),2506746728041),
  (([2075296, 2075296],[1037663]),63048581088616)]
def ops13 := ((true,1037663) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([2075296],[2075327]),65555327816657)]
def ops12 := ((false,2075296) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([4150592],[]),65555327816657)]
def ops11 := ((true,2075327) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([],[]),65555327816657)]
def ops10 := ((false,4150592) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([],[1]),65555327816657)]
def ops9 := ((false,0) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([],[]),65555327816657)]
def ops8 := ((true,1) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([],[3]),65555327816657)]
def ops7 := ((false,0) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([],[]),65555327816657)]
def ops6 := ((true,3) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([],[7]),65555327816657)]
def ops5 := ((false,0) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),65555327816657)]
def ops4 := ((true,7) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[15]),65555327816657)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),65555327816657)]
def ops2 := ((true,15) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[31]),65555327816657)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),65555327816657)]
def ops0 := ((true,31) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board6

namespace Board7
open RookGraph

def rows : List (Fin 17 × Bool) := [(5,false),(4,false),(3,false),(2,false),(1,false),(0,false),(0,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(16,false),(15,false),(14,false),(13,false),(12,false),(11,false),(10,false),(11,true),(12,true),(13,true),(14,true),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,false),(3,false),(4,false),(5,false),(6,true),(5,true),(4,true),(3,true),(2,true),(1,true),(0,true),(7,false),(7,true),(8,false),(8,true),(9,false),(9,true),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(16,true),(15,true),(14,true),(13,true),(12,true),(11,true)]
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

def t55 : Table := [(([],[31]),1)]
def ops55 := ((false,0) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([],[]),1)]
def ops54 := ((true,31) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([],[63]),1)]
def ops53 := ((false,0) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),1)]
def ops52 := ((true,63) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([1],[]),1)]
def ops51 := ((true,0) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0),
  (([1, 1, 1],[1, 1, 1]),0),
  (([1, 1, 1, 1],[1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1],[1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1, 1]),0)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0),
  (([3, 3, 3, 3],[1, 1, 1]),0),
  (([3, 3, 3, 3, 3],[1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1, 1]),0)]
def ops49 := ((true,1) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0),
  (([3, 3, 3, 3],[3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3],[3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3, 3]),0)]
def ops48 := ((false,0) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12),
  (([7, 7, 7, 7],[3, 3, 3]),0),
  (([7, 7, 7, 7, 7],[3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3, 3]),0)]
def ops47 := ((true,3) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([],[]),0),
  (([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36),
  (([7, 7, 7, 7],[7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7],[7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7, 7]),0)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([15],[]),1),
  (([15, 15],[7]),14),
  (([15, 15, 15],[7, 7]),72),
  (([15, 15, 15, 15],[7, 7, 7]),144),
  (([15, 15, 15, 15, 15],[7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7, 7]),0)]
def ops45 := ((true,7) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),0),
  (([15],[15]),1),
  (([15, 15],[15, 15]),28),
  (([15, 15, 15],[15, 15, 15]),216),
  (([15, 15, 15, 15],[15, 15, 15, 15]),576),
  (([15, 15, 15, 15, 15],[15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15, 15]),0)]
def ops44 := ((false,0) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([31],[]),1),
  (([31, 31],[15]),30),
  (([31, 31, 31],[15, 15]),300),
  (([31, 31, 31, 31],[15, 15, 15]),1440),
  (([31, 31, 31, 31, 31],[15, 15, 15, 15]),2880),
  (([31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15]),0),
  (([31, 31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15, 15]),0)]
def ops43 := ((true,15) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([],[]),0),
  (([31],[31]),1),
  (([31, 31],[31, 31]),60),
  (([31, 31, 31],[31, 31, 31]),900),
  (([31, 31, 31, 31],[31, 31, 31, 31]),5760),
  (([31, 31, 31, 31, 31],[31, 31, 31, 31, 31]),14400),
  (([31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31]),0),
  (([31, 31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31, 31]),0)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([63],[]),1),
  (([63, 63],[31]),62),
  (([63, 63, 63],[31, 31]),1080),
  (([63, 63, 63, 63],[31, 31, 31]),9360),
  (([63, 63, 63, 63, 63],[31, 31, 31, 31]),43200),
  (([63, 63, 63, 63, 63, 63],[31, 31, 31, 31, 31]),86400),
  (([63, 63, 63, 63, 63, 63, 63],[31, 31, 31, 31, 31, 31]),0)]
def ops41 := ((true,31) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),0),
  (([63],[63]),1),
  (([63, 63],[63, 63]),124),
  (([63, 63, 63],[63, 63, 63]),3240),
  (([63, 63, 63, 63],[63, 63, 63, 63]),37440),
  (([63, 63, 63, 63, 63],[63, 63, 63, 63, 63]),216000),
  (([63, 63, 63, 63, 63, 63],[63, 63, 63, 63, 63, 63]),518400),
  (([63, 63, 63, 63, 63, 63, 63],[63, 63, 63, 63, 63, 63, 63]),0)]
def ops40 := ((false,0) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([127],[]),1),
  (([127, 127],[63]),126),
  (([127, 127, 127],[63, 63]),3612),
  (([127, 127, 127, 127],[63, 63, 63]),50400),
  (([127, 127, 127, 127, 127],[63, 63, 63, 63]),403200),
  (([127, 127, 127, 127, 127, 127],[63, 63, 63, 63, 63]),1814400),
  (([127, 127, 127, 127, 127, 127, 127],[63, 63, 63, 63, 63, 63]),3628800)]
def ops39 := ((true,63) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([127],[127]),1),
  (([127, 127],[127, 127]),252),
  (([127, 127, 127],[127, 127, 127]),10836),
  (([127, 127, 127, 127],[127, 127, 127, 127]),201600),
  (([127, 127, 127, 127, 127],[127, 127, 127, 127, 127]),2016000),
  (([127, 127, 127, 127, 127, 127],[127, 127, 127, 127, 127, 127]),10886400),
  (([127, 127, 127, 127, 127, 127, 127],[127, 127, 127, 127, 127, 127, 127]),25401600)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([254],[]),1),
  (([254, 254],[127]),252),
  (([254, 254, 254],[127, 127]),10836),
  (([254, 254, 254, 254],[127, 127, 127]),201600),
  (([254, 254, 254, 254, 254],[127, 127, 127, 127]),2016000),
  (([254, 254, 254, 254, 254, 254],[127, 127, 127, 127, 127]),10886400),
  (([254, 254, 254, 254, 254, 254, 254],[127, 127, 127, 127, 127, 127]),25401600)]
def ops37 := ((true,127) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),1),
  (([254],[254]),252),
  (([254, 254],[254, 254]),10836),
  (([254, 254, 254],[254, 254, 254]),201600),
  (([254, 254, 254, 254],[254, 254, 254, 254]),2016000),
  (([254, 254, 254, 254, 254],[254, 254, 254, 254, 254]),10886400),
  (([254, 254, 254, 254, 254, 254],[254, 254, 254, 254, 254, 254]),25401600)]
def ops36 := ((false,254) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([509],[]),1),
  (([509, 509],[254]),504),
  (([509, 509, 509],[254, 254]),32508),
  (([509, 509, 509, 509],[254, 254, 254]),806400),
  (([509, 509, 509, 509, 509],[254, 254, 254, 254]),10080000),
  (([509, 509, 509, 509, 509, 509],[254, 254, 254, 254, 254]),65318400),
  (([509, 509, 509, 509, 509, 509, 509],[254, 254, 254, 254, 254, 254]),177811200)]
def ops35 := ((true,0) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([509],[509]),1),
  (([509, 509],[509, 509]),1008),
  (([509, 509, 509],[509, 509, 509]),97524),
  (([509, 509, 509, 509],[509, 509, 509, 509]),3225600),
  (([509, 509, 509, 509, 509],[509, 509, 509, 509, 509]),50400000),
  (([509, 509, 509, 509, 509, 509],[509, 509, 509, 509, 509, 509]),391910400),
  (([509, 509, 509, 509, 509, 509, 509],[509, 509, 509, 509, 509, 509, 509]),1244678400)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([1018],[]),1),
  (([1018, 1018],[509]),1008),
  (([1018, 1018, 1018],[509, 509]),97524),
  (([1018, 1018, 1018, 1018],[509, 509, 509]),3225600),
  (([1018, 1018, 1018, 1018, 1018],[509, 509, 509, 509]),50400000),
  (([1018, 1018, 1018, 1018, 1018, 1018],[509, 509, 509, 509, 509]),391910400),
  (([1018, 1018, 1018, 1018, 1018, 1018, 1018],[509, 509, 509, 509, 509, 509]),1244678400)]
def ops33 := ((true,509) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([1018],[1018]),1008),
  (([1018, 1018],[1018, 1018]),97524),
  (([1018, 1018, 1018],[1018, 1018, 1018]),3225600),
  (([1018, 1018, 1018, 1018],[1018, 1018, 1018, 1018]),50400000),
  (([1018, 1018, 1018, 1018, 1018],[1018, 1018, 1018, 1018, 1018]),391910400),
  (([1018, 1018, 1018, 1018, 1018, 1018],[1018, 1018, 1018, 1018, 1018, 1018]),1244678400)]
def ops32 := ((false,1018) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([2037],[]),1),
  (([2037, 2037],[1018]),2016),
  (([2037, 2037, 2037],[1018, 1018]),292572),
  (([2037, 2037, 2037, 2037],[1018, 1018, 1018]),12902400),
  (([2037, 2037, 2037, 2037, 2037],[1018, 1018, 1018, 1018]),252000000),
  (([2037, 2037, 2037, 2037, 2037, 2037],[1018, 1018, 1018, 1018, 1018]),2351462400),
  (([2037, 2037, 2037, 2037, 2037, 2037, 2037],[1018, 1018, 1018, 1018, 1018, 1018]),8712748800)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([2037],[2037]),1),
  (([2037, 2037],[2037, 2037]),4032),
  (([2037, 2037, 2037],[2037, 2037, 2037]),877716),
  (([2037, 2037, 2037, 2037],[2037, 2037, 2037, 2037]),51609600),
  (([2037, 2037, 2037, 2037, 2037],[2037, 2037, 2037, 2037, 2037]),1260000000),
  (([2037, 2037, 2037, 2037, 2037, 2037],[2037, 2037, 2037, 2037, 2037, 2037]),14108774400),
  (([2037, 2037, 2037, 2037, 2037, 2037, 2037],[2037, 2037, 2037, 2037, 2037, 2037, 2037]),60989241600)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([4074],[]),1),
  (([4074, 4074],[2037]),4032),
  (([4074, 4074, 4074],[2037, 2037]),877716),
  (([4074, 4074, 4074, 4074],[2037, 2037, 2037]),51609600),
  (([4074, 4074, 4074, 4074, 4074],[2037, 2037, 2037, 2037]),1260000000),
  (([4074, 4074, 4074, 4074, 4074, 4074],[2037, 2037, 2037, 2037, 2037]),14108774400),
  (([4074, 4074, 4074, 4074, 4074, 4074, 4074],[2037, 2037, 2037, 2037, 2037, 2037]),60989241600)]
def ops29 := ((true,2037) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([],[]),1),
  (([4074],[4074]),4032),
  (([4074, 4074],[4074, 4074]),877716),
  (([4074, 4074, 4074],[4074, 4074, 4074]),51609600),
  (([4074, 4074, 4074, 4074],[4074, 4074, 4074, 4074]),1260000000),
  (([4074, 4074, 4074, 4074, 4074],[4074, 4074, 4074, 4074, 4074]),14108774400),
  (([4074, 4074, 4074, 4074, 4074, 4074],[4074, 4074, 4074, 4074, 4074, 4074]),60989241600)]
def ops28 := ((false,4074) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([8149],[]),1),
  (([8149, 8149],[4074]),8064),
  (([8149, 8149, 8149],[4074, 4074]),2633148),
  (([8149, 8149, 8149, 8149],[4074, 4074, 4074]),206438400),
  (([8149, 8149, 8149, 8149, 8149],[4074, 4074, 4074, 4074]),6300000000),
  (([8149, 8149, 8149, 8149, 8149, 8149],[4074, 4074, 4074, 4074, 4074]),84652646400),
  (([8149, 8149, 8149, 8149, 8149, 8149, 8149],[4074, 4074, 4074, 4074, 4074, 4074]),426924691200)]
def ops27 := ((true,0) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([8149],[8149]),1),
  (([8149, 8149],[8149, 8149]),16128),
  (([8149, 8149, 8149],[8149, 8149, 8149]),7899444),
  (([8149, 8149, 8149, 8149],[8149, 8149, 8149, 8149]),825753600),
  (([8149, 8149, 8149, 8149, 8149],[8149, 8149, 8149, 8149, 8149]),31500000000),
  (([8149, 8149, 8149, 8149, 8149, 8149],[8149, 8149, 8149, 8149, 8149, 8149]),507915878400),
  (([8149, 8149, 8149, 8149, 8149, 8149, 8149],[8149, 8149, 8149, 8149, 8149, 8149, 8149]),2988472838400)]
def ops26 := ((false,0) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([16298],[]),1),
  (([16298, 16298],[8149]),16128),
  (([16298, 16298, 16298],[8149, 8149]),7899444),
  (([16298, 16298, 16298, 16298],[8149, 8149, 8149]),825753600),
  (([16298, 16298, 16298, 16298, 16298],[8149, 8149, 8149, 8149]),31500000000),
  (([16298, 16298, 16298, 16298, 16298, 16298],[8149, 8149, 8149, 8149, 8149]),507915878400),
  (([16298, 16298, 16298, 16298, 16298, 16298, 16298],[8149, 8149, 8149, 8149, 8149, 8149]),2988472838400)]
def ops25 := ((true,8149) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([16298],[16299]),16129),
  (([16298, 16298],[16299, 16299]),7931700),
  (([16298, 16298, 16298],[16299, 16299, 16299]),849451932),
  (([16298, 16298, 16298, 16298],[16299, 16299, 16299, 16299]),34803014400),
  (([16298, 16298, 16298, 16298, 16298],[16299, 16299, 16299, 16299, 16299]),665415878400),
  (([16298, 16298, 16298, 16298, 16298, 16298],[16299, 16299, 16299, 16299, 16299, 16299]),6035968108800)]
def ops24 := ((false,16298) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([32596],[]),16129),
  (([32596, 32596],[16299]),7931700),
  (([32596, 32596, 32596],[16299, 16299]),849451932),
  (([32596, 32596, 32596, 32596],[16299, 16299, 16299]),34803014400),
  (([32596, 32596, 32596, 32596, 32596],[16299, 16299, 16299, 16299]),665415878400),
  (([32596, 32596, 32596, 32596, 32596, 32596],[16299, 16299, 16299, 16299, 16299]),6035968108800)]
def ops23 := ((true,16299) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([32596],[32599]),7947829),
  (([32596, 32596],[32599, 32599]),865315332),
  (([32596, 32596, 32596],[32599, 32599, 32599]),37351370196),
  (([32596, 32596, 32596, 32596],[32599, 32599, 32599, 32599]),804627936000),
  (([32596, 32596, 32596, 32596, 32596],[32599, 32599, 32599, 32599, 32599]),9363047500800)]
def ops22 := ((false,32596) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([65192],[]),7947829),
  (([65192, 65192],[32599]),865315332),
  (([65192, 65192, 65192],[32599, 32599]),37351370196),
  (([65192, 65192, 65192, 65192],[32599, 32599, 32599]),804627936000),
  (([65192, 65192, 65192, 65192, 65192],[32599, 32599, 32599, 32599]),9363047500800)]
def ops21 := ((true,32599) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([65192],[65199]),873263161),
  (([65192, 65192],[65199, 65199]),39082000860),
  (([65192, 65192, 65192],[65199, 65199, 65199]),916682046588),
  (([65192, 65192, 65192, 65192],[65199, 65199, 65199, 65199]),12581559244800)]
def ops20 := ((false,65192) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([130384],[]),873263161),
  (([130384, 130384],[65199]),39082000860),
  (([130384, 130384, 130384],[65199, 65199]),916682046588),
  (([130384, 130384, 130384, 130384],[65199, 65199, 65199]),12581559244800)]
def ops19 := ((true,65199) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([130384],[130399]),39955264021),
  (([130384, 130384],[130399, 130399]),994846048308),
  (([130384, 130384, 130384],[130399, 130399, 130399]),15331605384564)]
def ops18 := ((false,130384) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([260768],[]),39955264021),
  (([260768, 260768],[130399]),994846048308),
  (([260768, 260768, 260768],[130399, 130399]),15331605384564)]
def ops17 := ((true,130399) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([260768],[260799]),1034801312329),
  (([260768, 260768],[260799, 260799]),17321297481180)]
def ops16 := ((false,260768) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([521536],[]),1034801312329),
  (([521536, 521536],[260799]),17321297481180)]
def ops15 := ((true,260799) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([521536],[521599]),18356098793509)]
def ops14 := ((false,521536) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([1043072],[]),18356098793509)]
def ops13 := ((true,521599) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([],[]),18356098793509)]
def ops12 := ((false,1043072) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([],[1]),18356098793509)]
def ops11 := ((false,0) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([],[]),18356098793509)]
def ops10 := ((true,1) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([],[3]),18356098793509)]
def ops9 := ((false,0) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([],[]),18356098793509)]
def ops8 := ((true,3) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([],[7]),18356098793509)]
def ops7 := ((false,0) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([],[]),18356098793509)]
def ops6 := ((true,7) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([],[15]),18356098793509)]
def ops5 := ((false,0) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),18356098793509)]
def ops4 := ((true,15) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[31]),18356098793509)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),18356098793509)]
def ops2 := ((true,31) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[63]),18356098793509)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),18356098793509)]
def ops0 := ((true,63) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board7

namespace Board8
open RookGraph

def rows : List (Fin 17 × Bool) := [(6,false),(5,false),(4,false),(3,false),(2,false),(1,false),(0,false),(0,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true),(7,true),(8,false),(8,true),(16,false),(15,false),(14,false),(13,false),(12,false),(11,false),(10,false),(9,false),(10,true),(11,true),(12,true),(13,true),(14,true),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,false),(3,false),(4,false),(5,false),(6,false),(7,true),(6,true),(5,true),(4,true),(3,true),(2,true),(1,true),(0,true),(8,false),(8,true),(9,false),(10,false),(11,false),(12,false),(13,false),(14,false),(15,false),(16,false),(16,true),(15,true),(14,true),(13,true),(12,true),(11,true),(10,true)]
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

def t55 : Table := [(([],[31]),1)]
def ops55 := ((false,0) : Bool × ℕ) :: ops56
theorem ok55 : Verified ops55 t55 := Verified.more ok56 (by decide +kernel)

def t54 : Table := [(([],[]),1)]
def ops54 := ((true,31) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([],[63]),1)]
def ops53 := ((false,0) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),1)]
def ops52 := ((true,63) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([],[127]),1)]
def ops51 := ((false,0) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([],[]),1)]
def ops50 := ((true,127) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([1],[]),1)]
def ops49 := ((true,0) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),0),
  (([1],[1]),1),
  (([1, 1],[1, 1]),0),
  (([1, 1, 1],[1, 1, 1]),0),
  (([1, 1, 1, 1],[1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1],[1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1, 1, 1]),0)]
def ops48 := ((false,0) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0),
  (([3, 3, 3, 3],[1, 1, 1]),0),
  (([3, 3, 3, 3, 3],[1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1, 1, 1]),0)]
def ops47 := ((true,1) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0),
  (([3, 3, 3, 3],[3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3],[3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3, 3, 3]),0)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12),
  (([7, 7, 7, 7],[3, 3, 3]),0),
  (([7, 7, 7, 7, 7],[3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3, 3, 3]),0)]
def ops45 := ((true,3) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([],[]),0),
  (([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36),
  (([7, 7, 7, 7],[7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7],[7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7, 7, 7]),0)]
def ops44 := ((false,0) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([15],[]),1),
  (([15, 15],[7]),14),
  (([15, 15, 15],[7, 7]),72),
  (([15, 15, 15, 15],[7, 7, 7]),144),
  (([15, 15, 15, 15, 15],[7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7, 7, 7]),0)]
def ops43 := ((true,7) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([],[]),0),
  (([15],[15]),1),
  (([15, 15],[15, 15]),28),
  (([15, 15, 15],[15, 15, 15]),216),
  (([15, 15, 15, 15],[15, 15, 15, 15]),576),
  (([15, 15, 15, 15, 15],[15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15, 15, 15]),0)]
def ops42 := ((false,0) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([31],[]),1),
  (([31, 31],[15]),30),
  (([31, 31, 31],[15, 15]),300),
  (([31, 31, 31, 31],[15, 15, 15]),1440),
  (([31, 31, 31, 31, 31],[15, 15, 15, 15]),2880),
  (([31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15]),0),
  (([31, 31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15, 15]),0),
  (([31, 31, 31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15, 15, 15]),0)]
def ops41 := ((true,15) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),0),
  (([31],[31]),1),
  (([31, 31],[31, 31]),60),
  (([31, 31, 31],[31, 31, 31]),900),
  (([31, 31, 31, 31],[31, 31, 31, 31]),5760),
  (([31, 31, 31, 31, 31],[31, 31, 31, 31, 31]),14400),
  (([31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31]),0),
  (([31, 31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31, 31]),0),
  (([31, 31, 31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31, 31, 31]),0)]
def ops40 := ((false,0) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([63],[]),1),
  (([63, 63],[31]),62),
  (([63, 63, 63],[31, 31]),1080),
  (([63, 63, 63, 63],[31, 31, 31]),9360),
  (([63, 63, 63, 63, 63],[31, 31, 31, 31]),43200),
  (([63, 63, 63, 63, 63, 63],[31, 31, 31, 31, 31]),86400),
  (([63, 63, 63, 63, 63, 63, 63],[31, 31, 31, 31, 31, 31]),0),
  (([63, 63, 63, 63, 63, 63, 63, 63],[31, 31, 31, 31, 31, 31, 31]),0)]
def ops39 := ((true,31) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([],[]),0),
  (([63],[63]),1),
  (([63, 63],[63, 63]),124),
  (([63, 63, 63],[63, 63, 63]),3240),
  (([63, 63, 63, 63],[63, 63, 63, 63]),37440),
  (([63, 63, 63, 63, 63],[63, 63, 63, 63, 63]),216000),
  (([63, 63, 63, 63, 63, 63],[63, 63, 63, 63, 63, 63]),518400),
  (([63, 63, 63, 63, 63, 63, 63],[63, 63, 63, 63, 63, 63, 63]),0),
  (([63, 63, 63, 63, 63, 63, 63, 63],[63, 63, 63, 63, 63, 63, 63, 63]),0)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([127],[]),1),
  (([127, 127],[63]),126),
  (([127, 127, 127],[63, 63]),3612),
  (([127, 127, 127, 127],[63, 63, 63]),50400),
  (([127, 127, 127, 127, 127],[63, 63, 63, 63]),403200),
  (([127, 127, 127, 127, 127, 127],[63, 63, 63, 63, 63]),1814400),
  (([127, 127, 127, 127, 127, 127, 127],[63, 63, 63, 63, 63, 63]),3628800),
  (([127, 127, 127, 127, 127, 127, 127, 127],[63, 63, 63, 63, 63, 63, 63]),0)]
def ops37 := ((true,63) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),0),
  (([127],[127]),1),
  (([127, 127],[127, 127]),252),
  (([127, 127, 127],[127, 127, 127]),10836),
  (([127, 127, 127, 127],[127, 127, 127, 127]),201600),
  (([127, 127, 127, 127, 127],[127, 127, 127, 127, 127]),2016000),
  (([127, 127, 127, 127, 127, 127],[127, 127, 127, 127, 127, 127]),10886400),
  (([127, 127, 127, 127, 127, 127, 127],[127, 127, 127, 127, 127, 127, 127]),25401600),
  (([127, 127, 127, 127, 127, 127, 127, 127],[127, 127, 127, 127, 127, 127, 127, 127]),0)]
def ops36 := ((false,0) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([255],[]),1),
  (([255, 255],[127]),254),
  (([255, 255, 255],[127, 127]),11592),
  (([255, 255, 255, 255],[127, 127, 127]),244944),
  (([255, 255, 255, 255, 255],[127, 127, 127, 127]),3024000),
  (([255, 255, 255, 255, 255, 255],[127, 127, 127, 127, 127]),22982400),
  (([255, 255, 255, 255, 255, 255, 255],[127, 127, 127, 127, 127, 127]),101606400),
  (([255, 255, 255, 255, 255, 255, 255, 255],[127, 127, 127, 127, 127, 127, 127]),203212800)]
def ops35 := ((true,127) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([255],[255]),1),
  (([255, 255],[255, 255]),508),
  (([255, 255, 255],[255, 255, 255]),34776),
  (([255, 255, 255, 255],[255, 255, 255, 255]),979776),
  (([255, 255, 255, 255, 255],[255, 255, 255, 255, 255]),15120000),
  (([255, 255, 255, 255, 255, 255],[255, 255, 255, 255, 255, 255]),137894400),
  (([255, 255, 255, 255, 255, 255, 255],[255, 255, 255, 255, 255, 255, 255]),711244800),
  (([255, 255, 255, 255, 255, 255, 255, 255],[255, 255, 255, 255, 255, 255, 255, 255]),1625702400)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([510],[]),1),
  (([510, 510],[255]),508),
  (([510, 510, 510],[255, 255]),34776),
  (([510, 510, 510, 510],[255, 255, 255]),979776),
  (([510, 510, 510, 510, 510],[255, 255, 255, 255]),15120000),
  (([510, 510, 510, 510, 510, 510],[255, 255, 255, 255, 255]),137894400),
  (([510, 510, 510, 510, 510, 510, 510],[255, 255, 255, 255, 255, 255]),711244800),
  (([510, 510, 510, 510, 510, 510, 510, 510],[255, 255, 255, 255, 255, 255, 255]),1625702400)]
def ops33 := ((true,255) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1),
  (([510],[510]),508),
  (([510, 510],[510, 510]),34776),
  (([510, 510, 510],[510, 510, 510]),979776),
  (([510, 510, 510, 510],[510, 510, 510, 510]),15120000),
  (([510, 510, 510, 510, 510],[510, 510, 510, 510, 510]),137894400),
  (([510, 510, 510, 510, 510, 510],[510, 510, 510, 510, 510, 510]),711244800),
  (([510, 510, 510, 510, 510, 510, 510],[510, 510, 510, 510, 510, 510, 510]),1625702400)]
def ops32 := ((false,510) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([1021],[]),1),
  (([1021, 1021],[510]),1016),
  (([1021, 1021, 1021],[510, 510]),104328),
  (([1021, 1021, 1021, 1021],[510, 510, 510]),3919104),
  (([1021, 1021, 1021, 1021, 1021],[510, 510, 510, 510]),75600000),
  (([1021, 1021, 1021, 1021, 1021, 1021],[510, 510, 510, 510, 510]),827366400),
  (([1021, 1021, 1021, 1021, 1021, 1021, 1021],[510, 510, 510, 510, 510, 510]),4978713600),
  (([1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021],[510, 510, 510, 510, 510, 510, 510]),13005619200)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([1021],[1021]),1),
  (([1021, 1021],[1021, 1021]),2032),
  (([1021, 1021, 1021],[1021, 1021, 1021]),312984),
  (([1021, 1021, 1021, 1021],[1021, 1021, 1021, 1021]),15676416),
  (([1021, 1021, 1021, 1021, 1021],[1021, 1021, 1021, 1021, 1021]),378000000),
  (([1021, 1021, 1021, 1021, 1021, 1021],[1021, 1021, 1021, 1021, 1021, 1021]),4964198400),
  (([1021, 1021, 1021, 1021, 1021, 1021, 1021],[1021, 1021, 1021, 1021, 1021, 1021, 1021]),34850995200),
  (([1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021],[1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021]),104044953600)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([2042],[]),1),
  (([2042, 2042],[1021]),2032),
  (([2042, 2042, 2042],[1021, 1021]),312984),
  (([2042, 2042, 2042, 2042],[1021, 1021, 1021]),15676416),
  (([2042, 2042, 2042, 2042, 2042],[1021, 1021, 1021, 1021]),378000000),
  (([2042, 2042, 2042, 2042, 2042, 2042],[1021, 1021, 1021, 1021, 1021]),4964198400),
  (([2042, 2042, 2042, 2042, 2042, 2042, 2042],[1021, 1021, 1021, 1021, 1021, 1021]),34850995200),
  (([2042, 2042, 2042, 2042, 2042, 2042, 2042, 2042],[1021, 1021, 1021, 1021, 1021, 1021, 1021]),104044953600)]
def ops29 := ((true,1021) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([2042],[2043]),2033),
  (([2042, 2042],[2043, 2043]),317048),
  (([2042, 2042, 2042],[2043, 2043, 2043]),16615368),
  (([2042, 2042, 2042, 2042],[2043, 2043, 2043, 2043]),440705664),
  (([2042, 2042, 2042, 2042, 2042],[2043, 2043, 2043, 2043, 2043]),6854198400),
  (([2042, 2042, 2042, 2042, 2042, 2042],[2043, 2043, 2043, 2043, 2043, 2043]),64636185600),
  (([2042, 2042, 2042, 2042, 2042, 2042, 2042],[2043, 2043, 2043, 2043, 2043, 2043, 2043]),348001920000)]
def ops28 := ((false,2042) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([4084],[]),2033),
  (([4084, 4084],[2043]),317048),
  (([4084, 4084, 4084],[2043, 2043]),16615368),
  (([4084, 4084, 4084, 4084],[2043, 2043, 2043]),440705664),
  (([4084, 4084, 4084, 4084, 4084],[2043, 2043, 2043, 2043]),6854198400),
  (([4084, 4084, 4084, 4084, 4084, 4084],[2043, 2043, 2043, 2043, 2043]),64636185600),
  (([4084, 4084, 4084, 4084, 4084, 4084, 4084],[2043, 2043, 2043, 2043, 2043, 2043]),348001920000)]
def ops27 := ((true,2043) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([4084],[4087]),319081),
  (([4084, 4084],[4087, 4087]),17249464),
  (([4084, 4084, 4084],[4087, 4087, 4087]),490551768),
  (([4084, 4084, 4084, 4084],[4087, 4087, 4087, 4087]),8617021056),
  (([4084, 4084, 4084, 4084, 4084],[4087, 4087, 4087, 4087, 4087]),98907177600),
  (([4084, 4084, 4084, 4084, 4084, 4084],[4087, 4087, 4087, 4087, 4087, 4087]),735819033600)]
def ops26 := ((false,4084) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([8168],[]),319081),
  (([8168, 8168],[4087]),17249464),
  (([8168, 8168, 8168],[4087, 4087]),490551768),
  (([8168, 8168, 8168, 8168],[4087, 4087, 4087]),8617021056),
  (([8168, 8168, 8168, 8168, 8168],[4087, 4087, 4087, 4087]),98907177600),
  (([8168, 8168, 8168, 8168, 8168, 8168],[4087, 4087, 4087, 4087, 4087]),735819033600)]
def ops25 := ((true,4087) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([8168],[8175]),17568545),
  (([8168, 8168],[8175, 8175]),525050696),
  (([8168, 8168, 8168],[8175, 8175, 8175]),10088676360),
  (([8168, 8168, 8168, 8168],[8175, 8175, 8175, 8175]),133375261824),
  (([8168, 8168, 8168, 8168, 8168],[8175, 8175, 8175, 8175, 8175]),1230354921600)]
def ops24 := ((false,8168) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([16336],[]),17568545),
  (([16336, 16336],[8175]),525050696),
  (([16336, 16336, 16336],[8175, 8175]),10088676360),
  (([16336, 16336, 16336, 16336],[8175, 8175, 8175]),133375261824),
  (([16336, 16336, 16336, 16336, 16336],[8175, 8175, 8175, 8175]),1230354921600)]
def ops23 := ((true,8175) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([16336],[16351]),542619241),
  (([16336, 16336],[16351, 16351]),11138777752),
  (([16336, 16336, 16336],[16351, 16351, 16351]),163641290904),
  (([16336, 16336, 16336, 16336],[16351, 16351, 16351, 16351]),1763855968896)]
def ops22 := ((false,16336) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([32672],[]),542619241),
  (([32672, 32672],[16351]),11138777752),
  (([32672, 32672, 32672],[16351, 16351]),163641290904),
  (([32672, 32672, 32672, 32672],[16351, 16351, 16351]),1763855968896)]
def ops21 := ((true,16351) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([32672],[32703]),11681396993),
  (([32672, 32672],[32703, 32703]),185918846408),
  (([32672, 32672, 32672],[32703, 32703, 32703]),2254779841608)]
def ops20 := ((false,32672) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([65344],[]),11681396993),
  (([65344, 65344],[32703]),185918846408),
  (([65344, 65344, 65344],[32703, 32703]),2254779841608)]
def ops19 := ((true,32703) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([65344],[65407]),197600243401),
  (([65344, 65344],[65407, 65407]),2626617534424)]
def ops18 := ((false,65344) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([130688],[]),197600243401),
  (([130688, 130688],[65407]),2626617534424)]
def ops17 := ((true,65407) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([130688],[130815]),2824217777825)]
def ops16 := ((false,130688) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([261376],[]),2824217777825)]
def ops15 := ((true,130815) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([],[]),2824217777825)]
def ops14 := ((false,261376) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([],[1]),2824217777825)]
def ops13 := ((false,0) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([],[]),2824217777825)]
def ops12 := ((true,1) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([],[3]),2824217777825)]
def ops11 := ((false,0) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([],[]),2824217777825)]
def ops10 := ((true,3) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([],[7]),2824217777825)]
def ops9 := ((false,0) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([],[]),2824217777825)]
def ops8 := ((true,7) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([],[15]),2824217777825)]
def ops7 := ((false,0) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([],[]),2824217777825)]
def ops6 := ((true,15) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([],[31]),2824217777825)]
def ops5 := ((false,0) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),2824217777825)]
def ops4 := ((true,31) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[63]),2824217777825)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),2824217777825)]
def ops2 := ((true,63) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[127]),2824217777825)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),2824217777825)]
def ops0 := ((true,127) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board8

namespace Board9
open RookGraph

def rows : List (Fin 17 × Bool) := [(3,false),(2,false),(1,false),(0,false),(0,true),(1,true),(2,true),(3,true),(4,true),(7,false),(6,false),(5,false),(5,true),(6,true),(7,true),(8,false),(8,true),(11,false),(10,false),(9,false),(9,true),(10,true),(11,true),(16,false),(15,false),(14,false),(13,false),(12,false),(13,true),(14,true),(15,true),(16,true)]
def cols : List (Fin 17 × Bool) := [(0,false),(1,false),(2,false),(3,false),(4,true),(3,true),(2,true),(1,true),(0,true),(5,false),(6,false),(7,false),(7,true),(6,true),(5,true),(8,false),(8,true),(9,false),(10,false),(11,false),(11,true),(10,true),(9,true),(12,false),(13,false),(14,false),(15,false),(16,false),(16,true),(15,true),(14,true),(13,true)]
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
  (([1, 1, 1, 1, 1],[1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1, 1, 1]),0),
  (([1, 1, 1, 1, 1, 1, 1, 1, 1],[1, 1, 1, 1, 1, 1, 1, 1, 1]),0)]
def ops54 := ((false,0) : Bool × ℕ) :: ops55
theorem ok54 : Verified ops54 t54 := Verified.more ok55 (by decide +kernel)

def t53 : Table := [(([3],[]),1),
  (([3, 3],[1]),2),
  (([3, 3, 3],[1, 1]),0),
  (([3, 3, 3, 3],[1, 1, 1]),0),
  (([3, 3, 3, 3, 3],[1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1, 1, 1]),0),
  (([3, 3, 3, 3, 3, 3, 3, 3, 3],[1, 1, 1, 1, 1, 1, 1, 1]),0)]
def ops53 := ((true,1) : Bool × ℕ) :: ops54
theorem ok53 : Verified ops53 t53 := Verified.more ok54 (by decide +kernel)

def t52 : Table := [(([],[]),0),
  (([3],[3]),1),
  (([3, 3],[3, 3]),4),
  (([3, 3, 3],[3, 3, 3]),0),
  (([3, 3, 3, 3],[3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3],[3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3, 3, 3]),0),
  (([3, 3, 3, 3, 3, 3, 3, 3, 3],[3, 3, 3, 3, 3, 3, 3, 3, 3]),0)]
def ops52 := ((false,0) : Bool × ℕ) :: ops53
theorem ok52 : Verified ops52 t52 := Verified.more ok53 (by decide +kernel)

def t51 : Table := [(([7],[]),1),
  (([7, 7],[3]),6),
  (([7, 7, 7],[3, 3]),12),
  (([7, 7, 7, 7],[3, 3, 3]),0),
  (([7, 7, 7, 7, 7],[3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3, 3, 3]),0),
  (([7, 7, 7, 7, 7, 7, 7, 7, 7],[3, 3, 3, 3, 3, 3, 3, 3]),0)]
def ops51 := ((true,3) : Bool × ℕ) :: ops52
theorem ok51 : Verified ops51 t51 := Verified.more ok52 (by decide +kernel)

def t50 : Table := [(([],[]),0),
  (([7],[7]),1),
  (([7, 7],[7, 7]),12),
  (([7, 7, 7],[7, 7, 7]),36),
  (([7, 7, 7, 7],[7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7],[7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7, 7, 7]),0),
  (([7, 7, 7, 7, 7, 7, 7, 7, 7],[7, 7, 7, 7, 7, 7, 7, 7, 7]),0)]
def ops50 := ((false,0) : Bool × ℕ) :: ops51
theorem ok50 : Verified ops50 t50 := Verified.more ok51 (by decide +kernel)

def t49 : Table := [(([15],[]),1),
  (([15, 15],[7]),14),
  (([15, 15, 15],[7, 7]),72),
  (([15, 15, 15, 15],[7, 7, 7]),144),
  (([15, 15, 15, 15, 15],[7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7, 7, 7]),0),
  (([15, 15, 15, 15, 15, 15, 15, 15, 15],[7, 7, 7, 7, 7, 7, 7, 7]),0)]
def ops49 := ((true,7) : Bool × ℕ) :: ops50
theorem ok49 : Verified ops49 t49 := Verified.more ok50 (by decide +kernel)

def t48 : Table := [(([],[]),0),
  (([15],[15]),1),
  (([15, 15],[15, 15]),28),
  (([15, 15, 15],[15, 15, 15]),216),
  (([15, 15, 15, 15],[15, 15, 15, 15]),576),
  (([15, 15, 15, 15, 15],[15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15, 15, 15]),0),
  (([15, 15, 15, 15, 15, 15, 15, 15, 15],[15, 15, 15, 15, 15, 15, 15, 15, 15]),0)]
def ops48 := ((false,0) : Bool × ℕ) :: ops49
theorem ok48 : Verified ops48 t48 := Verified.more ok49 (by decide +kernel)

def t47 : Table := [(([31],[]),1),
  (([31, 31],[15]),30),
  (([31, 31, 31],[15, 15]),300),
  (([31, 31, 31, 31],[15, 15, 15]),1440),
  (([31, 31, 31, 31, 31],[15, 15, 15, 15]),2880),
  (([31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15]),0),
  (([31, 31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15, 15]),0),
  (([31, 31, 31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15, 15, 15]),0),
  (([31, 31, 31, 31, 31, 31, 31, 31, 31],[15, 15, 15, 15, 15, 15, 15, 15]),0)]
def ops47 := ((true,15) : Bool × ℕ) :: ops48
theorem ok47 : Verified ops47 t47 := Verified.more ok48 (by decide +kernel)

def t46 : Table := [(([31],[31]),1),
  (([31, 31],[31, 31]),60),
  (([31, 31, 31],[31, 31, 31]),900),
  (([31, 31, 31, 31],[31, 31, 31, 31]),5760),
  (([31, 31, 31, 31, 31],[31, 31, 31, 31, 31]),14400),
  (([31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31]),0),
  (([31, 31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31, 31]),0),
  (([31, 31, 31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31, 31, 31]),0),
  (([31, 31, 31, 31, 31, 31, 31, 31, 31],[31, 31, 31, 31, 31, 31, 31, 31, 31]),0)]
def ops46 := ((false,0) : Bool × ℕ) :: ops47
theorem ok46 : Verified ops46 t46 := Verified.more ok47 (by decide +kernel)

def t45 : Table := [(([62],[]),1),
  (([62, 62],[31]),60),
  (([62, 62, 62],[31, 31]),900),
  (([62, 62, 62, 62],[31, 31, 31]),5760),
  (([62, 62, 62, 62, 62],[31, 31, 31, 31]),14400),
  (([62, 62, 62, 62, 62, 62],[31, 31, 31, 31, 31]),0),
  (([62, 62, 62, 62, 62, 62, 62],[31, 31, 31, 31, 31, 31]),0),
  (([62, 62, 62, 62, 62, 62, 62, 62],[31, 31, 31, 31, 31, 31, 31]),0),
  (([62, 62, 62, 62, 62, 62, 62, 62, 62],[31, 31, 31, 31, 31, 31, 31, 31]),0)]
def ops45 := ((true,31) : Bool × ℕ) :: ops46
theorem ok45 : Verified ops45 t45 := Verified.more ok46 (by decide +kernel)

def t44 : Table := [(([62],[63]),61),
  (([62, 62],[63, 62]),960),
  (([62, 62],[63, 63]),1020),
  (([62, 62, 62],[63, 62, 62]),6660),
  (([62, 62, 62],[63, 63, 62]),7560),
  (([62, 62, 62, 62],[63, 62, 62, 62]),20160),
  (([62, 62, 62, 62],[63, 63, 62, 62]),25920),
  (([62, 62, 62, 62, 62],[63, 62, 62, 62, 62]),14400),
  (([62, 62, 62, 62, 62],[63, 63, 62, 62, 62]),28800),
  (([62, 62, 62, 62, 62, 62],[63, 62, 62, 62, 62, 62]),0),
  (([62, 62, 62, 62, 62, 62],[63, 63, 62, 62, 62, 62]),0),
  (([62, 62, 62, 62, 62, 62, 62],[63, 62, 62, 62, 62, 62, 62]),0),
  (([62, 62, 62, 62, 62, 62, 62],[63, 63, 62, 62, 62, 62, 62]),0),
  (([62, 62, 62, 62, 62, 62, 62, 62],[63, 63, 62, 62, 62, 62, 62, 62]),0)]
def ops44 := ((false,62) : Bool × ℕ) :: ops45
theorem ok44 : Verified ops44 t44 := Verified.more ok45 (by decide +kernel)

def t43 : Table := [(([124],[]),61),
  (([124, 124],[62]),960),
  (([124, 124],[63]),1020),
  (([124, 124, 124],[62, 62]),6660),
  (([124, 124, 124],[63, 62]),7560),
  (([124, 124, 124, 124],[62, 62, 62]),20160),
  (([124, 124, 124, 124],[63, 62, 62]),25920),
  (([124, 124, 124, 124, 124],[62, 62, 62, 62]),14400),
  (([124, 124, 124, 124, 124],[63, 62, 62, 62]),28800),
  (([124, 124, 124, 124, 124, 124],[62, 62, 62, 62, 62]),0),
  (([124, 124, 124, 124, 124, 124],[63, 62, 62, 62, 62]),0),
  (([124, 124, 124, 124, 124, 124, 124],[62, 62, 62, 62, 62, 62]),0),
  (([124, 124, 124, 124, 124, 124, 124],[63, 62, 62, 62, 62, 62]),0),
  (([124, 124, 124, 124, 124, 124, 124, 124],[63, 62, 62, 62, 62, 62, 62]),0)]
def ops43 := ((true,63) : Bool × ℕ) :: ops44
theorem ok43 : Verified ops43 t43 := Verified.more ok44 (by decide +kernel)

def t42 : Table := [(([124],[127]),1081),
  (([124, 124],[127, 124]),8520),
  (([124, 124, 124],[127, 124, 124]),32580),
  (([124, 124, 124, 124],[127, 124, 124, 124]),48960),
  (([124, 124, 124, 124, 124],[127, 124, 124, 124, 124]),14400),
  (([124, 124, 124, 124, 124, 124],[127, 124, 124, 124, 124, 124]),0),
  (([124, 124, 124, 124, 124, 124, 124],[127, 124, 124, 124, 124, 124, 124]),0)]
def ops42 := ((false,124) : Bool × ℕ) :: ops43
theorem ok42 : Verified ops42 t42 := Verified.more ok43 (by decide +kernel)

def t41 : Table := [(([248],[]),1081),
  (([248, 248],[124]),8520),
  (([248, 248, 248],[124, 124]),32580),
  (([248, 248, 248, 248],[124, 124, 124]),48960),
  (([248, 248, 248, 248, 248],[124, 124, 124, 124]),14400),
  (([248, 248, 248, 248, 248, 248],[124, 124, 124, 124, 124]),0),
  (([248, 248, 248, 248, 248, 248, 248],[124, 124, 124, 124, 124, 124]),0)]
def ops41 := ((true,127) : Bool × ℕ) :: ops42
theorem ok41 : Verified ops41 t41 := Verified.more ok42 (by decide +kernel)

def t40 : Table := [(([],[]),1081),
  (([248],[248]),8520),
  (([248, 248],[248, 248]),32580),
  (([248, 248, 248],[248, 248, 248]),48960),
  (([248, 248, 248, 248],[248, 248, 248, 248]),14400),
  (([248, 248, 248, 248, 248],[248, 248, 248, 248, 248]),0),
  (([248, 248, 248, 248, 248, 248],[248, 248, 248, 248, 248, 248]),0)]
def ops40 := ((false,248) : Bool × ℕ) :: ops41
theorem ok40 : Verified ops40 t40 := Verified.more ok41 (by decide +kernel)

def t39 : Table := [(([497],[]),1081),
  (([497, 497],[248]),17040),
  (([497, 497, 497],[248, 248]),97740),
  (([497, 497, 497, 497],[248, 248, 248]),195840),
  (([497, 497, 497, 497, 497],[248, 248, 248, 248]),72000),
  (([497, 497, 497, 497, 497, 497],[248, 248, 248, 248, 248]),0),
  (([497, 497, 497, 497, 497, 497, 497],[248, 248, 248, 248, 248, 248]),0)]
def ops39 := ((true,0) : Bool × ℕ) :: ops40
theorem ok39 : Verified ops39 t39 := Verified.more ok40 (by decide +kernel)

def t38 : Table := [(([],[]),0),
  (([497],[1]),1081),
  (([497],[497]),1081),
  (([497, 497],[1, 1]),0),
  (([497, 497],[1, 497]),17040),
  (([497, 497],[497, 497]),34080),
  (([497, 497, 497],[1, 1, 497]),0),
  (([497, 497, 497],[1, 497, 497]),97740),
  (([497, 497, 497],[497, 497, 497]),293220),
  (([497, 497, 497, 497],[1, 1, 497, 497]),0),
  (([497, 497, 497, 497],[1, 497, 497, 497]),195840),
  (([497, 497, 497, 497],[497, 497, 497, 497]),783360),
  (([497, 497, 497, 497, 497],[1, 1, 497, 497, 497]),0),
  (([497, 497, 497, 497, 497],[1, 497, 497, 497, 497]),72000),
  (([497, 497, 497, 497, 497],[497, 497, 497, 497, 497]),360000),
  (([497, 497, 497, 497, 497, 497],[1, 1, 497, 497, 497, 497]),0),
  (([497, 497, 497, 497, 497, 497],[1, 497, 497, 497, 497, 497]),0),
  (([497, 497, 497, 497, 497, 497],[497, 497, 497, 497, 497, 497]),0),
  (([497, 497, 497, 497, 497, 497, 497],[1, 1, 497, 497, 497, 497, 497]),0),
  (([497, 497, 497, 497, 497, 497, 497],[1, 497, 497, 497, 497, 497, 497]),0)]
def ops38 := ((false,0) : Bool × ℕ) :: ops39
theorem ok38 : Verified ops38 t38 := Verified.more ok39 (by decide +kernel)

def t37 : Table := [(([995],[]),1081),
  (([995, 995],[1]),2162),
  (([995, 995],[497]),19202),
  (([995, 995, 995],[1, 497]),51120),
  (([995, 995, 995],[497, 497]),199980),
  (([995, 995, 995, 995],[1, 497, 497]),390960),
  (([995, 995, 995, 995],[497, 497, 497]),1368720),
  (([995, 995, 995, 995, 995],[1, 497, 497, 497]),979200),
  (([995, 995, 995, 995, 995],[497, 497, 497, 497]),3988800),
  (([995, 995, 995, 995, 995, 995],[1, 497, 497, 497, 497]),432000),
  (([995, 995, 995, 995, 995, 995],[497, 497, 497, 497, 497]),2160000),
  (([995, 995, 995, 995, 995, 995, 995],[1, 497, 497, 497, 497, 497]),0),
  (([995, 995, 995, 995, 995, 995, 995],[497, 497, 497, 497, 497, 497]),0)]
def ops37 := ((true,1) : Bool × ℕ) :: ops38
theorem ok37 : Verified ops37 t37 := Verified.more ok38 (by decide +kernel)

def t36 : Table := [(([],[]),0),
  (([995],[3]),1081),
  (([995],[995]),1081),
  (([995, 995],[3, 995]),21364),
  (([995, 995],[995, 995]),38404),
  (([995, 995, 995],[3, 995, 995]),302220),
  (([995, 995, 995],[995, 995, 995]),599940),
  (([995, 995, 995, 995],[3, 995, 995, 995]),2541600),
  (([995, 995, 995, 995],[995, 995, 995, 995]),5474880),
  (([995, 995, 995, 995, 995],[3, 995, 995, 995, 995]),7905600),
  (([995, 995, 995, 995, 995],[995, 995, 995, 995, 995]),19944000),
  (([995, 995, 995, 995, 995, 995],[3, 995, 995, 995, 995, 995]),4320000),
  (([995, 995, 995, 995, 995, 995],[995, 995, 995, 995, 995, 995]),12960000),
  (([995, 995, 995, 995, 995, 995, 995],[3, 995, 995, 995, 995, 995, 995]),0)]
def ops36 := ((false,0) : Bool × ℕ) :: ops37
theorem ok36 : Verified ops36 t36 := Verified.more ok37 (by decide +kernel)

def t35 : Table := [(([1991],[]),1081),
  (([1991, 1991],[995]),23526),
  (([1991, 1991, 1991],[995, 995]),417432),
  (([1991, 1991, 1991, 1991],[995, 995, 995]),4941360),
  (([1991, 1991, 1991, 1991, 1991],[995, 995, 995, 995]),35280000),
  (([1991, 1991, 1991, 1991, 1991, 1991],[995, 995, 995, 995, 995]),123984000),
  (([1991, 1991, 1991, 1991, 1991, 1991, 1991],[995, 995, 995, 995, 995, 995]),90720000)]
def ops35 := ((true,3) : Bool × ℕ) :: ops36
theorem ok35 : Verified ops35 t35 := Verified.more ok36 (by decide +kernel)

def t34 : Table := [(([1991],[1991]),1081),
  (([1991, 1991],[1991, 1991]),47052),
  (([1991, 1991, 1991],[1991, 1991, 1991]),1252296),
  (([1991, 1991, 1991, 1991],[1991, 1991, 1991, 1991]),19765440),
  (([1991, 1991, 1991, 1991, 1991],[1991, 1991, 1991, 1991, 1991]),176400000),
  (([1991, 1991, 1991, 1991, 1991, 1991],[1991, 1991, 1991, 1991, 1991, 1991]),743904000),
  (([1991, 1991, 1991, 1991, 1991, 1991, 1991],[1991, 1991, 1991, 1991, 1991, 1991, 1991]),635040000)]
def ops34 := ((false,0) : Bool × ℕ) :: ops35
theorem ok34 : Verified ops34 t34 := Verified.more ok35 (by decide +kernel)

def t33 : Table := [(([3982],[]),1081),
  (([3982, 3982],[1991]),47052),
  (([3982, 3982, 3982],[1991, 1991]),1252296),
  (([3982, 3982, 3982, 3982],[1991, 1991, 1991]),19765440),
  (([3982, 3982, 3982, 3982, 3982],[1991, 1991, 1991, 1991]),176400000),
  (([3982, 3982, 3982, 3982, 3982, 3982],[1991, 1991, 1991, 1991, 1991]),743904000),
  (([3982, 3982, 3982, 3982, 3982, 3982, 3982],[1991, 1991, 1991, 1991, 1991, 1991]),635040000)]
def ops33 := ((true,1991) : Bool × ℕ) :: ops34
theorem ok33 : Verified ops33 t33 := Verified.more ok34 (by decide +kernel)

def t32 : Table := [(([],[]),1081),
  (([3982],[3982]),47052),
  (([3982, 3982],[3982, 3982]),1252296),
  (([3982, 3982, 3982],[3982, 3982, 3982]),19765440),
  (([3982, 3982, 3982, 3982],[3982, 3982, 3982, 3982]),176400000),
  (([3982, 3982, 3982, 3982, 3982],[3982, 3982, 3982, 3982, 3982]),743904000),
  (([3982, 3982, 3982, 3982, 3982, 3982],[3982, 3982, 3982, 3982, 3982, 3982]),635040000)]
def ops32 := ((false,3982) : Bool × ℕ) :: ops33
theorem ok32 : Verified ops32 t32 := Verified.more ok33 (by decide +kernel)

def t31 : Table := [(([7965],[]),1081),
  (([7965, 7965],[3982]),94104),
  (([7965, 7965, 7965],[3982, 3982]),3756888),
  (([7965, 7965, 7965, 7965],[3982, 3982, 3982]),79061760),
  (([7965, 7965, 7965, 7965, 7965],[3982, 3982, 3982, 3982]),882000000),
  (([7965, 7965, 7965, 7965, 7965, 7965],[3982, 3982, 3982, 3982, 3982]),4463424000),
  (([7965, 7965, 7965, 7965, 7965, 7965, 7965],[3982, 3982, 3982, 3982, 3982, 3982]),4445280000)]
def ops31 := ((true,0) : Bool × ℕ) :: ops32
theorem ok31 : Verified ops31 t31 := Verified.more ok32 (by decide +kernel)

def t30 : Table := [(([7965],[7965]),1081),
  (([7965, 7965],[7965, 7965]),188208),
  (([7965, 7965, 7965],[7965, 7965, 7965]),11270664),
  (([7965, 7965, 7965, 7965],[7965, 7965, 7965, 7965]),316247040),
  (([7965, 7965, 7965, 7965, 7965],[7965, 7965, 7965, 7965, 7965]),4410000000),
  (([7965, 7965, 7965, 7965, 7965, 7965],[7965, 7965, 7965, 7965, 7965, 7965]),26780544000),
  (([7965, 7965, 7965, 7965, 7965, 7965, 7965],[7965, 7965, 7965, 7965, 7965, 7965, 7965]),31116960000)]
def ops30 := ((false,0) : Bool × ℕ) :: ops31
theorem ok30 : Verified ops30 t30 := Verified.more ok31 (by decide +kernel)

def t29 : Table := [(([15930],[]),1081),
  (([15930, 15930],[7965]),188208),
  (([15930, 15930, 15930],[7965, 7965]),11270664),
  (([15930, 15930, 15930, 15930],[7965, 7965, 7965]),316247040),
  (([15930, 15930, 15930, 15930, 15930],[7965, 7965, 7965, 7965]),4410000000),
  (([15930, 15930, 15930, 15930, 15930, 15930],[7965, 7965, 7965, 7965, 7965]),26780544000),
  (([15930, 15930, 15930, 15930, 15930, 15930, 15930],[7965, 7965, 7965, 7965, 7965, 7965]),31116960000)]
def ops29 := ((true,7965) : Bool × ℕ) :: ops30
theorem ok29 : Verified ops29 t29 := Verified.more ok30 (by decide +kernel)

def t28 : Table := [(([15930],[15931]),189289),
  (([15930, 15930],[15931, 15930]),11458872),
  (([15930, 15930],[15931, 15931]),11647080),
  (([15930, 15930, 15930],[15931, 15930, 15930]),327517704),
  (([15930, 15930, 15930],[15931, 15931, 15930]),338788368),
  (([15930, 15930, 15930, 15930],[15931, 15930, 15930, 15930]),4726247040),
  (([15930, 15930, 15930, 15930],[15931, 15931, 15930, 15930]),5042494080),
  (([15930, 15930, 15930, 15930, 15930],[15931, 15930, 15930, 15930, 15930]),31190544000),
  (([15930, 15930, 15930, 15930, 15930],[15931, 15931, 15930, 15930, 15930]),35600544000),
  (([15930, 15930, 15930, 15930, 15930, 15930],[15931, 15931, 15930, 15930, 15930, 15930]),84678048000)]
def ops28 := ((false,15930) : Bool × ℕ) :: ops29
theorem ok28 : Verified ops28 t28 := Verified.more ok29 (by decide +kernel)

def t27 : Table := [(([31860],[]),189289),
  (([31860, 31860],[15930]),11458872),
  (([31860, 31860],[15931]),11647080),
  (([31860, 31860, 31860],[15930, 15930]),327517704),
  (([31860, 31860, 31860],[15931, 15930]),338788368),
  (([31860, 31860, 31860, 31860],[15930, 15930, 15930]),4726247040),
  (([31860, 31860, 31860, 31860],[15931, 15930, 15930]),5042494080),
  (([31860, 31860, 31860, 31860, 31860],[15930, 15930, 15930, 15930]),31190544000),
  (([31860, 31860, 31860, 31860, 31860],[15931, 15930, 15930, 15930]),35600544000),
  (([31860, 31860, 31860, 31860, 31860, 31860],[15931, 15930, 15930, 15930, 15930]),84678048000)]
def ops27 := ((true,15931) : Bool × ℕ) :: ops28
theorem ok27 : Verified ops27 t27 := Verified.more ok28 (by decide +kernel)

def t26 : Table := [(([31860],[31863]),11836369),
  (([31860, 31860],[31863, 31860]),350247240),
  (([31860, 31860, 31860],[31863, 31860, 31860]),5370011784),
  (([31860, 31860, 31860, 31860],[31863, 31860, 31860, 31860]),40326791040),
  (([31860, 31860, 31860, 31860, 31860],[31863, 31860, 31860, 31860, 31860]),115868592000)]
def ops26 := ((false,31860) : Bool × ℕ) :: ops27
theorem ok26 : Verified ops26 t26 := Verified.more ok27 (by decide +kernel)

def t25 : Table := [(([63720],[]),11836369),
  (([63720, 63720],[31860]),350247240),
  (([63720, 63720, 63720],[31860, 31860]),5370011784),
  (([63720, 63720, 63720, 63720],[31860, 31860, 31860]),40326791040),
  (([63720, 63720, 63720, 63720, 63720],[31860, 31860, 31860, 31860]),115868592000)]
def ops25 := ((true,31863) : Bool × ℕ) :: ops26
theorem ok25 : Verified ops25 t25 := Verified.more ok26 (by decide +kernel)

def t24 : Table := [(([],[]),11836369),
  (([63720],[63720]),350247240),
  (([63720, 63720],[63720, 63720]),5370011784),
  (([63720, 63720, 63720],[63720, 63720, 63720]),40326791040),
  (([63720, 63720, 63720, 63720],[63720, 63720, 63720, 63720]),115868592000)]
def ops24 := ((false,63720) : Bool × ℕ) :: ops25
theorem ok24 : Verified ops24 t24 := Verified.more ok25 (by decide +kernel)

def t23 : Table := [(([127441],[]),11836369),
  (([127441, 127441],[63720]),700494480),
  (([127441, 127441, 127441],[63720, 63720]),16110035352),
  (([127441, 127441, 127441, 127441],[63720, 63720, 63720]),161307164160),
  (([127441, 127441, 127441, 127441, 127441],[63720, 63720, 63720, 63720]),579342960000)]
def ops23 := ((true,0) : Bool × ℕ) :: ops24
theorem ok23 : Verified ops23 t23 := Verified.more ok24 (by decide +kernel)

def t22 : Table := [(([],[]),0),
  (([127441],[1]),11836369),
  (([127441],[127441]),11836369),
  (([127441, 127441],[1, 1]),0),
  (([127441, 127441],[1, 127441]),700494480),
  (([127441, 127441],[127441, 127441]),1400988960),
  (([127441, 127441, 127441],[1, 1, 127441]),0),
  (([127441, 127441, 127441],[1, 127441, 127441]),16110035352),
  (([127441, 127441, 127441],[127441, 127441, 127441]),48330106056),
  (([127441, 127441, 127441, 127441],[1, 1, 127441, 127441]),0),
  (([127441, 127441, 127441, 127441],[1, 127441, 127441, 127441]),161307164160),
  (([127441, 127441, 127441, 127441],[127441, 127441, 127441, 127441]),645228656640),
  (([127441, 127441, 127441, 127441, 127441],[1, 1, 127441, 127441, 127441]),0),
  (([127441, 127441, 127441, 127441, 127441],[1, 127441, 127441, 127441, 127441]),579342960000)]
def ops22 := ((false,0) : Bool × ℕ) :: ops23
theorem ok22 : Verified ops22 t22 := Verified.more ok23 (by decide +kernel)

def t21 : Table := [(([254883],[]),11836369),
  (([254883, 254883],[1]),23672738),
  (([254883, 254883],[127441]),724167218),
  (([254883, 254883, 254883],[1, 127441]),2101483440),
  (([254883, 254883, 254883],[127441, 127441]),20313002232),
  (([254883, 254883, 254883, 254883],[1, 127441, 127441]),64440141408),
  (([254883, 254883, 254883, 254883],[127441, 127441, 127441]),354627588384),
  (([254883, 254883, 254883, 254883, 254883],[1, 127441, 127441, 127441]),806535820800),
  (([254883, 254883, 254883, 254883, 254883],[127441, 127441, 127441, 127441]),3805486243200)]
def ops21 := ((true,1) : Bool × ℕ) :: ops22
theorem ok21 : Verified ops21 t21 := Verified.more ok22 (by decide +kernel)

def t20 : Table := [(([],[]),0),
  (([254883],[3]),11836369),
  (([254883],[254883]),11836369),
  (([254883, 254883],[3, 254883]),747839956),
  (([254883, 254883],[254883, 254883]),1448334436),
  (([254883, 254883, 254883],[3, 254883, 254883]),24515969112),
  (([254883, 254883, 254883],[254883, 254883, 254883]),60939006696),
  (([254883, 254883, 254883, 254883],[3, 254883, 254883, 254883]),547948012608),
  (([254883, 254883, 254883, 254883],[254883, 254883, 254883, 254883]),1418510353536),
  (([254883, 254883, 254883, 254883, 254883],[3, 254883, 254883, 254883, 254883]),7031629526400)]
def ops20 := ((false,0) : Bool × ℕ) :: ops21
theorem ok20 : Verified ops20 t20 := Verified.more ok21 (by decide +kernel)

def t19 : Table := [(([509767],[]),11836369),
  (([509767, 509767],[254883]),771512694),
  (([509767, 509767, 509767],[254883, 254883]),28860972420),
  (([509767, 509767, 509767, 509767],[254883, 254883, 254883]),791704039392),
  (([509767, 509767, 509767, 509767, 509767],[254883, 254883, 254883, 254883]),14124181294080)]
def ops19 := ((true,3) : Bool × ℕ) :: ops20
theorem ok19 : Verified ops19 t19 := Verified.more ok20 (by decide +kernel)

def t18 : Table := [(([509767],[509767]),11836369),
  (([509767, 509767],[509767, 509767]),1543025388),
  (([509767, 509767, 509767],[509767, 509767, 509767]),86582917260),
  (([509767, 509767, 509767, 509767],[509767, 509767, 509767, 509767]),3166816157568),
  (([509767, 509767, 509767, 509767, 509767],[509767, 509767, 509767, 509767, 509767]),70620906470400)]
def ops18 := ((false,0) : Bool × ℕ) :: ops19
theorem ok18 : Verified ops18 t18 := Verified.more ok19 (by decide +kernel)

def t17 : Table := [(([1019534],[]),11836369),
  (([1019534, 1019534],[509767]),1543025388),
  (([1019534, 1019534, 1019534],[509767, 509767]),86582917260),
  (([1019534, 1019534, 1019534, 1019534],[509767, 509767, 509767]),3166816157568),
  (([1019534, 1019534, 1019534, 1019534, 1019534],[509767, 509767, 509767, 509767]),70620906470400)]
def ops17 := ((true,509767) : Bool × ℕ) :: ops18
theorem ok17 : Verified ops17 t17 := Verified.more ok18 (by decide +kernel)

def t16 : Table := [(([1019534],[1019535]),1554861757),
  (([1019534, 1019534],[1019535, 1019535]),89668968036),
  (([1019534, 1019534, 1019534],[1019535, 1019535, 1019535]),3426564909348),
  (([1019534, 1019534, 1019534, 1019534],[1019535, 1019535, 1019535, 1019535]),83288171100672)]
def ops16 := ((false,1019534) : Bool × ℕ) :: ops17
theorem ok16 : Verified ops16 t16 := Verified.more ok17 (by decide +kernel)

def t15 : Table := [(([2039068],[]),1554861757),
  (([2039068, 2039068],[1019535]),89668968036),
  (([2039068, 2039068, 2039068],[1019535, 1019535]),3426564909348),
  (([2039068, 2039068, 2039068, 2039068],[1019535, 1019535, 1019535]),83288171100672)]
def ops15 := ((true,1019535) : Bool × ℕ) :: ops16
theorem ok15 : Verified ops15 t15 := Verified.more ok16 (by decide +kernel)

def t14 : Table := [(([2039068],[2039071]),91223829793),
  (([2039068, 2039068],[2039071, 2039071]),3605902845420),
  (([2039068, 2039068, 2039068],[2039071, 2039071, 2039071]),93567865828716)]
def ops14 := ((false,2039068) : Bool × ℕ) :: ops15
theorem ok14 : Verified ops14 t14 := Verified.more ok15 (by decide +kernel)

def t13 : Table := [(([4078136],[]),91223829793),
  (([4078136, 4078136],[2039071]),3605902845420),
  (([4078136, 4078136, 4078136],[2039071, 2039071]),93567865828716)]
def ops13 := ((true,2039071) : Bool × ℕ) :: ops14
theorem ok13 : Verified ops13 t13 := Verified.more ok14 (by decide +kernel)

def t12 : Table := [(([4078136],[4078143]),3697126675213),
  (([4078136, 4078136],[4078143, 4078143]),100779671519556)]
def ops12 := ((false,4078136) : Bool × ℕ) :: ops13
theorem ok12 : Verified ops12 t12 := Verified.more ok13 (by decide +kernel)

def t11 : Table := [(([8156272],[]),3697126675213),
  (([8156272, 8156272],[4078143]),100779671519556)]
def ops11 := ((true,4078143) : Bool × ℕ) :: ops12
theorem ok11 : Verified ops11 t11 := Verified.more ok12 (by decide +kernel)

def t10 : Table := [(([8156272],[8156287]),104476798194769)]
def ops10 := ((false,8156272) : Bool × ℕ) :: ops11
theorem ok10 : Verified ops10 t10 := Verified.more ok11 (by decide +kernel)

def t9 : Table := [(([16312544],[]),104476798194769)]
def ops9 := ((true,8156287) : Bool × ℕ) :: ops10
theorem ok9 : Verified ops9 t9 := Verified.more ok10 (by decide +kernel)

def t8 : Table := [(([],[]),104476798194769)]
def ops8 := ((false,16312544) : Bool × ℕ) :: ops9
theorem ok8 : Verified ops8 t8 := Verified.more ok9 (by decide +kernel)

def t7 : Table := [(([],[1]),104476798194769)]
def ops7 := ((false,0) : Bool × ℕ) :: ops8
theorem ok7 : Verified ops7 t7 := Verified.more ok8 (by decide +kernel)

def t6 : Table := [(([],[]),104476798194769)]
def ops6 := ((true,1) : Bool × ℕ) :: ops7
theorem ok6 : Verified ops6 t6 := Verified.more ok7 (by decide +kernel)

def t5 : Table := [(([],[3]),104476798194769)]
def ops5 := ((false,0) : Bool × ℕ) :: ops6
theorem ok5 : Verified ops5 t5 := Verified.more ok6 (by decide +kernel)

def t4 : Table := [(([],[]),104476798194769)]
def ops4 := ((true,3) : Bool × ℕ) :: ops5
theorem ok4 : Verified ops4 t4 := Verified.more ok5 (by decide +kernel)

def t3 : Table := [(([],[7]),104476798194769)]
def ops3 := ((false,0) : Bool × ℕ) :: ops4
theorem ok3 : Verified ops3 t3 := Verified.more ok4 (by decide +kernel)

def t2 : Table := [(([],[]),104476798194769)]
def ops2 := ((true,7) : Bool × ℕ) :: ops3
theorem ok2 : Verified ops2 t2 := Verified.more ok3 (by decide +kernel)

def t1 : Table := [(([],[15]),104476798194769)]
def ops1 := ((false,0) : Bool × ℕ) :: ops2
theorem ok1 : Verified ops1 t1 := Verified.more ok2 (by decide +kernel)

def t0 : Table := [(([],[]),104476798194769)]
def ops0 := ((true,15) : Bool × ℕ) :: ops1
theorem ok0 : Verified ops0 t0 := Verified.more ok1 (by decide +kernel)

end Board9
