import SignedChargeCompact26
namespace EP273.SignedChargeCompact26
open EP273.SignedChargeCompact EP273.SignedRawFast EP273.DeepInventoryData26 EP273.SignedRawLeaf
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def getFees : Nat→List Fee
  | 0=>fees0
  | 1=>fees1
  | 2=>fees2
  | 3=>fees3
  | 4=>fees4
  | 5=>fees5
  | 6=>fees6
  | 7=>fees7
  | 8=>fees8
  | 9=>fees9
  | 10=>fees10
  | 11=>fees11
  | 12=>fees12
  | 13=>fees13
  | 14=>fees14
  | 15=>fees15
  | 16=>fees16
  | 17=>fees17
  | 18=>fees18
  | 19=>fees19
  | 20=>fees20
  | 21=>fees21
  | 22=>fees22
  | 23=>fees23
  | 24=>fees24
  | 25=>fees25
  | 26=>fees26
  | _=>[]
theorem getFees_exact (i:Nat) (h:i≤spec.branch.length) : compact spec buckets frozenInfos frozen0 frozen7 i=getFees i := by
  have hi:i≤26:=h
  have he:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16∨i=17∨i=18∨i=19∨i=20∨i=21∨i=22∨i=23∨i=24∨i=25∨i=26:=by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fee0_exact
  · exact fee1_exact
  · exact fee2_exact
  · exact fee3_exact
  · exact fee4_exact
  · exact fee5_exact
  · exact fee6_exact
  · exact fee7_exact
  · exact fee8_exact
  · exact fee9_exact
  · exact fee10_exact
  · exact fee11_exact
  · exact fee12_exact
  · exact fee13_exact
  · exact fee14_exact
  · exact fee15_exact
  · exact fee16_exact
  · exact fee17_exact
  · exact fee18_exact
  · exact fee19_exact
  · exact fee20_exact
  · exact fee21_exact
  · exact fee22_exact
  · exact fee23_exact
  · exact fee24_exact
  · exact fee25_exact
  · exact fee26_exact
theorem getBaseOK (i:Nat) (h:i≤spec.branch.length) : baseOK spec buckets frozen0 frozen7 i=true := by
  have hi:i≤26:=h
  have he:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16∨i=17∨i=18∨i=19∨i=20∨i=21∨i=22∨i=23∨i=24∨i=25∨i=26:=by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
#print axioms getFees_exact
#print axioms getBaseOK
end EP273.SignedChargeCompact26
