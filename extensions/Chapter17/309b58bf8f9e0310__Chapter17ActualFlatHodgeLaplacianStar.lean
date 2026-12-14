import CannasHarness.Chapter17ActualCoordinateHodgeStarSquare

/-! For the actual continuous alternating fields in a fixed oriented
Euclidean orthonormal frame, prove the printed codifferential signs
and star commutation with the true exterior-derivative Laplacian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

noncomputable section
open scoped BigOperators

namespace CannasHarness.Ch17HodgeStar

abbrev CoordField (d k : ℕ) := CoordSpace d → CoordAlt d k

variable {d k l : ℕ}

/-- Actual signed exterior differentiation of alternating fields. -/
def frameExterior (α : CoordField d k) : CoordField d (k+1) :=
  fun x => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α x)

theorem frameExterior_eval (α : CoordField d k) (x : CoordSpace d)
    (v : Fin (k+1) → CoordSpace d) :
    frameExterior α x v =
      ∑ i : Fin (k+1), (-1 : ℤ)^i.val • fderiv ℝ α x (v i) (i.removeNth v) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _

/-- In top degree the actual exterior derivative vanishes, not merely
the outward term of the chosen degree convention. -/
theorem frameExterior_top (α : CoordField d d) : frameExterior α = 0 := by
  funext x
  apply coordinateAlt_ext_ordered_frame
  intro s
  have hcard := Finset.card_le_card (Finset.subset_univ s.val)
  rw [s.property,Finset.card_univ,Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self d hcard).elim

theorem frameExterior_smul (c : ℝ) (α : CoordField d k) :
    frameExterior (c • α) = c • frameExterior α := by
  funext x
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (c • α) x) =
    c • ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α x)
  have hderiv : fderiv ℝ (c • α) x = c • fderiv ℝ α x :=
    congrFun (fderiv_const_smul_field (𝕜:=ℝ) (f:=α) c) x
  rw [hderiv,ContinuousAlternatingMap.alternatizeUncurryFin_smul]

def frameStar (h : k+l=d) (α : CoordField d k) : CoordField d l :=
  fun x => coordinateHodgeStar h (α x)

theorem frameStar_smul (h : k+l=d) (c : ℝ) (α : CoordField d k) :
    frameStar h (c • α) = c • frameStar h α := by
  funext x
  exact (coordinateHodgeStar h).map_smul c (α x)

theorem frameStar_add (h : k+l=d) (α β : CoordField d k) :
    frameStar h (α+β) = frameStar h α + frameStar h β := by
  funext x
  exact (coordinateHodgeStar h).map_add (α x) (β x)

theorem frameStar_zero (h : k+l=d) : frameStar h 0 = 0 := by
  funext x
  exact (coordinateHodgeStar h).map_zero

theorem frameStar_square (h : k+l=d) (α : CoordField d k) :
    frameStar ((Nat.add_comm l k).trans h) (frameStar h α) =
      (-1 : ℝ)^(k*l) • α := by
  funext x
  exact coordinateHodgeStar_square h (α x)

theorem lowerEdgeDegree (h : (k+1)+l=d) : k+(l+1)=d := by omega

theorem fromLowerEdgeDegree (h : k+(l+1)=d) : (k+1)+l=d := by omega

theorem mirrorEdgeDegree (h : (k+1)+l=d) : (l+1)+k=d := by omega

/-- The author's sign at the input degree q. -/
def printedCodiffSign (d q : ℕ) : ℝ := (-1)^(d*(q+1)+1)

/-- On the actual adjacent degrees k+1,k, the printed
codifferential is the signed star/derivative/star composite. -/
def frameCodifferential (h : (k+1)+l=d) (α : CoordField d (k+1)) :
    CoordField d k :=
  printedCodiffSign d (k+1) •
    frameStar (mirrorEdgeDegree h) (frameExterior (frameStar h α))

private theorem neg_pow_times_self (q : ℕ) :
    (-1 : ℝ)^q * (-1 : ℝ)^q = 1 := by
  rw [← pow_add,← two_mul]
  exact (even_two_mul q).neg_one_pow

theorem printedCodiffSign_mirror (h : (k+1)+l=d) :
    printedCodiffSign d (k+1) = printedCodiffSign d (l+1) := by
  unfold printedCodiffSign
  let a := d*(k+1+1)+1
  let b := d*(l+1+1)+1
  have he : k+1+1+(l+1+1)=d+3 := by omega
  have hab : a+b=d*(d+1)+2*(d+1) := by
    calc
      _ = d*(k+1+1+(l+1+1))+2 := by dsimp [a,b]; ring
      _ = _ := by rw [he]; ring
  have hp : (-1 : ℝ)^a * (-1 : ℝ)^b = 1 := by
    rw [← pow_add]
    exact (show Even (a+b) from hab.symm ▸
      (Nat.even_mul_succ_self d).add (even_two_mul (d+1))).neg_one_pow
  calc
    (-1 : ℝ)^a = (-1 : ℝ)^a * ((-1 : ℝ)^b * (-1 : ℝ)^b) := by
      rw [neg_pow_times_self,mul_one]
    _ = ((-1 : ℝ)^a * (-1 : ℝ)^b) * (-1 : ℝ)^b := (mul_assoc _ _ _).symm
    _ = (-1 : ℝ)^b := by rw [hp,one_mul]

theorem frameStar_codifferential_on_edge (h : (k+1)+l=d)
    (α : CoordField d (k+1)) :
    frameStar (lowerEdgeDegree h) (frameCodifferential h α) =
      (printedCodiffSign d (k+1) * (-1 : ℝ)^(k*(l+1))) •
        frameExterior (frameStar h α) := by
  rw [frameCodifferential,frameStar_smul,
    frameStar_square (mirrorEdgeDegree h) (frameExterior (frameStar h α)),
    smul_smul,Nat.mul_comm (l+1) k]

theorem frameCodifferential_frameStar_on_edge (h : (k+1)+l=d)
    (α : CoordField d k) :
    frameCodifferential (mirrorEdgeDegree h) (frameStar (lowerEdgeDegree h) α) =
      (printedCodiffSign d (l+1) * (-1 : ℝ)^(k*(l+1))) •
        frameStar h (frameExterior α) := by
  rw [frameCodifferential,frameStar_square (lowerEdgeDegree h) α,
    frameExterior_smul,frameStar_smul,smul_smul]

theorem frameStar_outgoing_term_at_edge (h : (k+1)+l=d)
    (α : CoordField d k) :
    frameStar (lowerEdgeDegree h) (frameCodifferential h (frameExterior α)) =
      frameExterior (frameCodifferential (mirrorEdgeDegree h) (frameStar (lowerEdgeDegree h) α)) := by
  rw [frameStar_codifferential_on_edge,frameCodifferential_frameStar_on_edge,
    frameExterior_smul,printedCodiffSign_mirror h]

theorem frameStar_incoming_term_at_edge (h : (k+1)+l=d)
    (α : CoordField d (k+1)) :
    frameStar h (frameExterior (frameCodifferential h α)) =
      frameCodifferential (mirrorEdgeDegree h) (frameExterior (frameStar h α)) := by
  unfold frameCodifferential
  rw [frameExterior_smul,frameStar_smul,printedCodiffSign_mirror h]

/-- dδ: no incoming degree at the bottom. -/
def frameIncoming : {k l : ℕ} → (k+l=d) → CoordField d k → CoordField d k
  | 0, _, _, _ => 0
  | _+1, _, h, α => frameExterior (frameCodifferential h α)

/-- δd: no outgoing degree at the top. -/
def frameOutgoing : {k l : ℕ} → (k+l=d) → CoordField d k → CoordField d k
  | _, 0, _, _ => 0
  | _, _+1, h, α => frameCodifferential (fromLowerEdgeDegree h) (frameExterior α)

theorem frameStar_incoming (h : k+l=d) (α : CoordField d k) :
    frameStar h (frameIncoming h α) =
      frameOutgoing ((Nat.add_comm l k).trans h) (frameStar h α) := by
  cases k with
  | zero => exact frameStar_zero h
  | succ k => exact frameStar_incoming_term_at_edge h α

theorem frameStar_outgoing (h : k+l=d) (α : CoordField d k) :
    frameStar h (frameOutgoing h α) =
      frameIncoming ((Nat.add_comm l k).trans h) (frameStar h α) := by
  cases l with
  | zero => exact frameStar_zero h
  | succ l => exact frameStar_outgoing_term_at_edge (fromLowerEdgeDegree h) α

/-- The author's dδ+δd with both endpoint conventions. -/
def frameLaplacian (h : k+l=d) (α : CoordField d k) : CoordField d k :=
  frameIncoming h α + frameOutgoing h α

/-- The actual flat-frame exercise: star exchanges the two terms. -/
theorem frameLaplacian_frameStar_commutes (h : k+l=d) (α : CoordField d k) :
    frameLaplacian ((Nat.add_comm l k).trans h) (frameStar h α) =
      frameStar h (frameLaplacian h α) := by
  unfold frameLaplacian
  rw [frameStar_add,frameStar_incoming,frameStar_outgoing,add_comm]

#print axioms frameExterior_eval
#print axioms frameExterior_top
#print axioms frameExterior_smul
#print axioms frameStar_smul
#print axioms frameStar_add
#print axioms frameStar_zero
#print axioms frameStar_square
#print axioms printedCodiffSign_mirror
#print axioms frameStar_codifferential_on_edge
#print axioms frameCodifferential_frameStar_on_edge
#print axioms frameStar_outgoing_term_at_edge
#print axioms frameStar_incoming_term_at_edge
#print axioms frameStar_incoming
#print axioms frameStar_outgoing
#print axioms frameLaplacian_frameStar_commutes
end CannasHarness.Ch17HodgeStar
