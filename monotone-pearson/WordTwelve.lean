import WordOctic
namespace TripleSearch
namespace FirstTwelve
open SwitchPoly

def parameter : List Int :=
  [27635818927791946473891580572099598483636134980889861858224993,
   -109165802724942696855840596453645161982917576596884754736001560,
   189799478503603114874438172590482209415990169864556411497717780,
   -194420966767192549761080054356405054705976879806759259581133184,
   131305617885774285992539281868350165615215523857189552693447572,
   -61713362414326996021825878362766785746359739100653838417727904,
   20716670332560924137141326083150113274006252712959857304075744,
   -5010444907196947963351172071438005703163088408405353467224704,
   868386420129692718723137658218030713538044290699215157883712,
   -105488626810535799827713091125297445509413839560226261995520,
   8534635715996743136870154897481733483708706762874031436800,
   -409793757956497390338584750596388726268985665773604249600,
   8541628852995669384984801923022357378996906331905331200]

def reduced (p : Nat) := parameter.map (fun a => (a % (p:Int)).toNat)

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

def f17_0 : Poly := [5, 3, 4, 16, 5, 9, 9, 0, 0, 1, 1, 4, 1]
theorem split17 : reduced 17 = times 17 12 f17_0 := by decide +kernel
theorem unitf17_0_4 : unitGap 17 f17_0 4 [2, 5, 9, 0, 7, 9, 2, 0, 9, 2, 5] [15, 10, 4, 2, 8, 0, 8, 1, 4, 9] = true := by decide +kernel
theorem unitf17_0_5 : unitGap 17 f17_0 5 [12, 14, 8, 1, 14, 6, 6, 1, 6, 6, 16, 16] [11, 16, 15, 11, 13, 0, 9, 9, 16, 6, 1] = true := by decide +kernel
theorem unitf17_0_6 : unitGap 17 f17_0 6 [15, 0, 5, 1, 1, 11, 16, 9, 5, 1, 1, 6] [16, 10, 0, 14, 12, 15, 16, 16, 8, 11, 4] = true := by decide +kernel

def f13_0 : Poly := [11, 1]
def f13_1 : Poly := [1, 9, 6, 2, 11, 1, 4, 6, 3, 7, 12, 1]
theorem split13 : reduced 13 = times 13 10 (product 13 f13_0 f13_1) := by decide +kernel
theorem unitf13_1_3 : unitGap 13 f13_1 3 [5, 12, 12, 10, 9, 5, 3, 8, 9, 10, 9] [5, 12, 3, 1, 3, 3, 4, 0, 8, 1] = true := by decide +kernel
theorem unitf13_1_4 : unitGap 13 f13_1 4 [5, 0, 6, 6, 3, 1, 2, 11, 12, 10] [2, 11, 0, 4, 5, 10, 10, 3, 4] = true := by decide +kernel
theorem unitf13_1_5 : unitGap 13 f13_1 5 [9, 5, 5, 12, 2, 4, 11, 9, 6, 8, 12] [0, 6, 6, 11, 9, 4, 12, 5, 1, 8] = true := by decide +kernel

def f131_0 : Poly := [124, 13, 1]
def f131_1 : Poly := [70, 91, 113, 48, 6, 37, 14, 59, 62, 100, 1]
theorem split131 : reduced 131 = times 131 6 (product 131 f131_0 f131_1) := by decide +kernel
theorem unitf131_0_1 : unitGap 131 f131_0 1 [105, 127] [123] = true := by decide +kernel
theorem unitf131_1_1 : unitGap 131 f131_1 1 [122, 14, 109, 68, 116, 25, 15, 9, 81, 65] [128, 41, 110, 91, 54, 85, 15, 51, 73] = true := by decide +kernel
theorem twoQuintics : gap 131 f131_1 5 = List.replicate 10 0 := by decide +kernel

#print axioms split17
#print axioms unitf17_0_4
#print axioms unitf17_0_5
#print axioms unitf17_0_6
#print axioms split13
#print axioms unitf13_1_3
#print axioms unitf13_1_4
#print axioms unitf13_1_5
#print axioms split131
#print axioms unitf131_0_1
#print axioms unitf131_1_1
#print axioms twoQuintics
end FirstTwelve


namespace SecondTwelve
open SwitchPoly

def parameter : List Int :=
  [43952658749714243964649074992383437695038329900,
   -184058844539725363278222209351482403667677254936,
   341977879956130262814666562933157650884737737008,
   -377120768074007691699682454363916135516296971108,
   276719881453210311844768831657061600368220553353,
   -143102420238353855589559322744164737274844062840,
   53746317993564226039022473644026103898144475564,
   -14839267331334340455675454988698815413395353952,
   3001608632108579736941370398846529448830830396,
   -435073174209100529067837757840704328483396384,
   42844801217100857851544527662445590013221696,
   -2544646378130775077585222670908098335380416,
   67019618000290837561176839628735673733472]

def reduced (p : Nat) := parameter.map (fun a => (a % (p:Int)).toNat)

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

def f67_0 : Poly := [16, 60, 21, 14, 40, 33, 32, 58, 31, 27, 24, 10, 1]
theorem split67 : reduced 67 = times 67 11 f67_0 := by decide +kernel
theorem unitf67_0_4 : unitGap 67 f67_0 4 [52, 62, 44, 41, 32, 7, 38, 44, 54, 10, 37, 47] [17, 7, 26, 62, 10, 7, 40, 54, 10, 47, 17] = true := by decide +kernel
theorem unitf67_0_5 : unitGap 67 f67_0 5 [27, 25, 12, 44, 38, 39, 24, 17, 44, 24, 12, 41] [43, 51, 51, 24, 59, 3, 31, 65, 47, 58, 66] = true := by decide +kernel
theorem unitf67_0_6 : unitGap 67 f67_0 6 [7, 30, 18, 5, 26, 36, 30, 50, 35, 39, 8, 53] [15, 20, 37, 5, 3, 14, 0, 55, 51, 30, 13] = true := by decide +kernel

def f61_0 : Poly := [3, 1]
def f61_1 : Poly := [19, 4, 3, 10, 16, 13, 4, 18, 22, 37, 12, 1]
theorem split61 : reduced 61 = times 61 40 (product 61 f61_0 f61_1) := by decide +kernel
theorem unitf61_1_3 : unitGap 61 f61_1 3 [38, 29, 28, 55, 35, 5, 14, 8, 54, 20, 24] [36, 47, 5, 10, 55, 58, 32, 30, 47, 35] = true := by decide +kernel
theorem unitf61_1_4 : unitGap 61 f61_1 4 [31, 29, 53, 31, 9, 6, 13, 52, 3, 41, 29] [42, 1, 1, 19, 31, 51, 43, 10, 19, 46] = true := by decide +kernel
theorem unitf61_1_5 : unitGap 61 f61_1 5 [37, 46, 44, 18, 56, 10, 54, 24, 2, 31, 5] [45, 53, 7, 8, 41, 14, 46, 41, 45, 39] = true := by decide +kernel

def f139_0 : Poly := [94, 1]
def f139_1 : Poly := [126, 1]
def f139_2 : Poly := [131, 1]
def f139_3 : Poly := [35, 113, 1]
def f139_4 : Poly := [129, 11, 105, 32, 94, 126, 136, 1]
theorem split139 : reduced 139 = times 139 81 (product 139 f139_0 (product 139 f139_1 (product 139 f139_2 (product 139 f139_3 f139_4)))) := by decide +kernel
theorem unitf139_3_1 : unitGap 139 f139_3 1 [96, 14] [28] = true := by decide +kernel
theorem unitf139_4_2 : unitGap 139 f139_4 2 [3, 104, 99, 52, 105, 81, 66] [28, 58, 26, 114, 132, 137] = true := by decide +kernel
theorem unitf139_4_3 : unitGap 139 f139_4 3 [119, 82, 130, 106, 83, 35, 15] [91, 51, 111, 49, 43, 55] = true := by decide +kernel

#print axioms split67
#print axioms unitf67_0_4
#print axioms unitf67_0_5
#print axioms unitf67_0_6
#print axioms split61
#print axioms unitf61_1_3
#print axioms unitf61_1_4
#print axioms unitf61_1_5
#print axioms split139
#print axioms unitf139_3_1
#print axioms unitf139_4_2
#print axioms unitf139_4_3
end SecondTwelve
end TripleSearch
