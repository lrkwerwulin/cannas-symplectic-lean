import CannasHarness.Chapter10GrayNativeContactCoordinates

/-! The actual normalized Reeb solution is smooth on a genuine open
neighborhood of a regular central contact covector jet. Neither
regularity in a neighborhood nor a local field is supplied. Reuse
the exact historical rank-one inverse, rather than re-proving it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Smooth.Ch10ActualLocalReebModel
open Ch10GrayRankOneSolver Ch10GrayNativeContactCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_model_exterior_contDiffOn (a : E→Covector E)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (dCoordinate a) U := by
  let D : E→Pairing E := fderiv ℝ a
  let flip : Pairing E ≃ₗᵢ[ℝ] Pairing E := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  have hD : ContDiffOn ℝ ∞ D U := by
    have h := ha.fderivWithin hU.uniqueDiffOn (by rw [ENat.coe_top_add_one])
    exact h.congr (fun x hx=>(fderivWithin_of_mem_nhds (hU.mem_nhds hx)).symm)
  have hFlip : ContDiff ℝ ∞ (fun B : Pairing E=>B.flip) :=
    LinearIsometry.contDiff (𝕜:=ℝ) (n:=∞) (E:=Pairing E) (F:=Pairing E) flip.toLinearIsometry
  exact hD.sub (hFlip.comp_contDiffOn hD)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem model_contact_reeb_normalized_of_augment
    (a : Covector E) (b : Pairing E) (hskew : ∀ u v,b u v= -b v u)
    (hi : (augment a b).IsInvertible) (hpos : (1/2:ℝ)<a (reeb a b)) :
    a (reeb a b)=1 ∧ (∀ v,b (reeb a b) v=0) ∧ RegularPair a b := by
  let R := reeb a b
  have hI : augment a b R=a := hi.self_apply_inverse a
  have hRR : b R R=0 := by have h := hskew R R; linarith
  have hEval (v : E) : b R v+a R*a v=a v := by
    simpa only [augment_apply] using congrArg (fun f : Covector E=>f v) hI
  have hDiag := hEval R
  rw [hRR,zero_add] at hDiag
  have hprod : a R*(a R-1)=0 := by linarith [hDiag]
  have hR : a R=1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · change (1/2:ℝ)<a R at hpos
      linarith
    · linarith
  have hZero (v : E) : b R v=0 := by
    have hv := hEval v
    rw [hR,one_mul] at hv
    linarith
  refine ⟨hR,hZero,⟨?_,hskew,?_⟩⟩
  · intro h
    rw [h] at hR
    exact zero_ne_one hR
  · intro u hu hKer
    have hUR : b u R=0 := by rw [hskew u R,hZero,neg_zero]
    have hAll (v : E) : b u v=0 := by
      let v₀ := v-a v • R
      have h₀ : a v₀=0 := by
        change a (v-a v • R)=0
        rw [map_sub,map_smul,hR,smul_eq_mul,mul_one,sub_self]
      have hv : v=v₀+a v • R := by dsimp [v₀]; abel
      have hh : b u (v₀+a v • R)=0 := by
        rw [map_add,map_smul,hKer v₀ h₀,hUR,smul_zero,add_zero]
      rw [←hv] at hh
      exact hh
    have hA : augment a b u=0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [augment_apply,hAll,hu,zero_mul,add_zero]
      rfl
    obtain ⟨L,hL⟩ := hi
    apply L.injective
    rw [map_zero]
    change (L : E→L[ℝ]Covector E) u=0
    rw [hL]
    exact hA

/-- An actual open Reeb neighborhood extracted from smoothness and
the verified center regularity. Positivity selects the original
normalized branch, so no Reeb solution or persisting inverse is
given among the hypotheses. -/
theorem exists_actual_model_reeb_germ (a : E→Covector E)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) {p : E} (hp : p∈U)
    (hreg : RegularPair (a p) (dCoordinate a p)) :
    ∃ W : Set E,IsOpen W ∧ p∈W ∧ W⊆U ∧
      ContDiffOn ℝ ∞ (fun y=>reeb (a y) (dCoordinate a y)) W ∧
      ∀ y∈W, a y (reeb (a y) (dCoordinate a y))=1 ∧
        (∀ v,dCoordinate a y (reeb (a y) (dCoordinate a y)) v=0) ∧
        RegularPair (a y) (dCoordinate a y) := by
  let b := dCoordinate a
  let L : E→Pairing E := fun y=>augment (a y) (b y)
  let D : Set (Pairing E) := range ((↑) : (E≃L[ℝ]Covector E)→Pairing E)
  let V := U∩L ⁻¹' D
  have hB : ContDiffOn ℝ ∞ b U := local_model_exterior_contDiffOn a hU ha
  have hL : ContDiffOn ℝ ∞ L U := hB.add (ha.smulRight ha)
  have hD : IsOpen D := ContinuousLinearEquiv.isOpen
  have hV : IsOpen V := hL.continuousOn.isOpen_inter_preimage hU hD
  have hpV : p∈V := ⟨hp,⟨augmentEquiv (a p) (b p) hreg,coe_augmentEquiv (a p) (b p) hreg⟩⟩
  let R : E→E := fun y=>reeb (a y) (b y)
  have hI : ContDiffOn ℝ ∞ (fun y=>inverseAugment (a y) (b y)) V := by
    intro y hy
    have hi : (L y).IsInvertible := hy.2
    exact hi.contDiffAt_map_inverse.comp_contDiffWithinAt y ((hL.mono inter_subset_left) y hy)
  have hR : ContDiffOn ℝ ∞ R V := hI.clm_apply (ha.mono inter_subset_left)
  let H : E→ℝ := fun y=>a y (R y)
  have hH : ContDiffOn ℝ ∞ H V := (ha.mono inter_subset_left).clm_apply hR
  let W := V∩H ⁻¹' Ioi (1/2:ℝ)
  have hW : IsOpen W := hH.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  have hP : p∈W := by
    refine ⟨hpV,?_⟩
    change (1/2:ℝ)<a p (reeb (a p) (b p))
    rw [(reeb_solves hreg).1]
    norm_num
  refine ⟨W,hW,hP,inter_subset_left.trans inter_subset_left,hR.mono inter_subset_left,?_⟩
  intro y hy
  exact model_contact_reeb_normalized_of_augment (a y) (b y) (dCoordinate_skew a y) hy.1.2 hy.2

#print axioms local_model_exterior_contDiffOn
#print axioms model_contact_reeb_normalized_of_augment
#print axioms exists_actual_model_reeb_germ
end CannasHarness.Smooth.Ch10ActualLocalReebModel

