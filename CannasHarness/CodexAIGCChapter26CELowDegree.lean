import CannasHarness.CodexAIGCUnnumbered26CEC2
import CannasHarness.CodexAIGCChapter25RightTranslationChart

/-! §26.2 PDF173:b003 and b009: genuine continuous alternating
Chevalley–Eilenberg differentials in the first positive degrees. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch26CEH1
open Ch25Curvature VectorField

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

private abbrev br (X Y : D) := lieBracketAtUnit (G := G) X Y

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem br_self (X : D) : br (G := G) X X = 0 := by
  unfold br lieBracketAtUnit
  rw [mlieBracket_self]
  rfl

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem br_swap (X Y : D) : br (G := G) X Y = -br (G := G) Y X := by
  unfold br lieBracketAtUnit
  rw [mlieBracket_swap]
  rfl

private theorem br_add_left (X Y Z : D) :
    br (G := G) (X+Y) Z = br (G := G) X Z + br (G := G) Y Z := by
  simp only [br, ← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G),map_add,add_apply]

private theorem br_add_right (X Y Z : D) :
    br (G := G) X (Y+Z) = br (G := G) X Y + br (G := G) X Z := by
  simp only [br, ← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G),map_add]

private theorem br_smul_left (r : ℝ) (X Y : D) :
    br (G := G) (r • X) Y = r • br (G := G) X Y := by
  simp only [br, ← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G),map_smul,smul_apply]

private theorem br_smul_right (r : ℝ) (X Y : D) :
    br (G := G) X (r • Y) = r • br (G := G) X Y := by
  simp only [br, ← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G),map_smul]

private def oneDiffCAM (c : D →L[ℝ] ℝ) : Ch26ChevalleyCochain D 2 where
  toAlternatingMap :=
    { toFun := fun v => -c (br (G := G) (v 0) (v 1))
      map_update_add' := by
        intro _ v i x y
        fin_cases i
        · simp [br_add_left (G := G),neg_add_rev,add_comm]
        · simp [br_add_right (G := G),neg_add_rev,add_comm]
      map_update_smul' := by
        intro _ v i r x
        fin_cases i
        · simp [br_smul_left (G := G)]
        · simp [br_smul_right (G := G)]
      map_eq_zero_of_eq' := by
        intro v i j h hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · change v 0 = v 1 at h
          simp [h,br_self (G := G)]
        · change v 1 = v 0 at h
          simp [h,br_self (G := G)]
        · exact False.elim (hij rfl) }
  cont := by
    have hB : Continuous (fun v : Fin 2 → D =>
        (connectionAdjointDifferential (G := G) (v 0)) (v 1)) :=
      ((connectionAdjointDifferential (G := G)).continuous.comp (continuous_apply 0)).clm_apply
        (continuous_apply 1)
    simpa only [br,Function.comp_apply,Pi.neg_apply,connectionAdjointDifferential_eq_lieBracketAtUnit (G := G)] using
      (c.continuous.comp hB).neg

/-- The actual degree-one CE operator into continuous alternating
two-cochains. The operator is constructed, not supplied. -/
def nativeCEOne (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [LieGroup 𝓘(ℝ,D) ∞ G] : Ch26ChevalleyCochain D 1 →ₗ[ℝ] Ch26ChevalleyCochain D 2 where
  toFun c := oneDiffCAM (G := G) (covectorEquiv.symm c)
  map_add' a b := by
    ext v
    change -(covectorEquiv.symm (a+b)) (br (G := G) (v 0) (v 1)) =
      -(covectorEquiv.symm a) (br (G := G) (v 0) (v 1)) -
      (covectorEquiv.symm b) (br (G := G) (v 0) (v 1))
    rw [map_add,add_apply]
    ring
  map_smul' r a := by
    ext v
    change -(covectorEquiv.symm (r • a)) (br (G := G) (v 0) (v 1)) =
      r * (-(covectorEquiv.symm a) (br (G := G) (v 0) (v 1)))
    rw [map_smul,smul_apply,smul_eq_mul]
    ring

theorem nativeCEOne_apply (c : D →L[ℝ] ℝ) (v : Fin 2 → D) :
    nativeCEOne G (covectorEquiv c) v = -c (lieBracketAtUnit (G := G) (v 0) (v 1)) := by
  change -(covectorEquiv.symm (covectorEquiv c)) _ = _
  rw [LinearEquiv.symm_apply_apply]

theorem nativeCEOne_formula (a : Ch26ChevalleyCochain D 1) (v : Fin 2 → D) :
    nativeCEOne G a v = ch26ChevalleyEvalSucc (G := G) 0 a v := by
  obtain ⟨c,rfl⟩ := covectorEquiv.surjective a
  rw [nativeCEOne_apply]
  simp [ch26ChevalleyEvalSucc, Fin.sum_univ_two,covectorEquiv_apply]

#print axioms nativeCEOne
#print axioms nativeCEOne_formula

private abbrev ap (a : Ch26ChevalleyCochain D 2) (x y : D) := a ![x,y]

private theorem pair_add_left (a : Ch26ChevalleyCochain D 2) (x y z : D) :
    ap a (x+y) z = ap a x z + ap a y z := by
  have hu (r : D) : Function.update ![(0:D),z] (0 : Fin 2) r = ![r,z] := by
    ext i; fin_cases i <;> simp [Function.update]
  simpa only [hu] using a.map_update_add ![0,z] (0 : Fin 2) x y

private theorem pair_add_right (a : Ch26ChevalleyCochain D 2) (x y z : D) :
    ap a x (y+z) = ap a x y + ap a x z := by
  have hu (r : D) : Function.update ![x,(0:D)] (1 : Fin 2) r = ![x,r] := by
    ext i; fin_cases i <;> simp [Function.update]
  simpa only [hu] using a.map_update_add ![x,0] (1 : Fin 2) y z

private theorem pair_smul_left (a : Ch26ChevalleyCochain D 2) (r : ℝ) (x y : D) :
    ap a (r • x) y = r • ap a x y := by
  have hu (z : D) : Function.update ![(0:D),y] (0 : Fin 2) z = ![z,y] := by
    ext i; fin_cases i <;> simp [Function.update]
  simpa only [hu] using a.map_update_smul ![0,y] (0 : Fin 2) r x

private theorem pair_smul_right (a : Ch26ChevalleyCochain D 2) (r : ℝ) (x y : D) :
    ap a x (r • y) = r • ap a x y := by
  have hu (z : D) : Function.update ![x,(0:D)] (1 : Fin 2) z = ![x,z] := by
    ext i; fin_cases i <;> simp [Function.update]
  simpa only [hu] using a.map_update_smul ![x,0] (1 : Fin 2) r y

private theorem pair_neg_left (a : Ch26ChevalleyCochain D 2) (x y : D) :
    ap a (-x) y = -ap a x y := by
  simpa only [neg_one_smul] using pair_smul_left a (-1) x y

private theorem pair_zero_left (a : Ch26ChevalleyCochain D 2) (x : D) :
    ap a 0 x = 0 := a.map_coord_zero (0 : Fin 2) (show (![0,x] : Fin 2 → D) 0 = 0 from rfl)

private def ce2Scalar (a : Ch26ChevalleyCochain D 2) (x y z : D) : ℝ :=
  -ap a (br (G := G) x y) z + ap a (br (G := G) x z) y - ap a (br (G := G) y z) x

private def ch26CEFin3DecEq : DecidableEq (Fin 3) := inferInstance

private def twoDiffCAM (a : Ch26ChevalleyCochain D 2) : Ch26ChevalleyCochain D 3 where
  toAlternatingMap :=
    { toFun := fun u => ce2Scalar (G := G) a (u 0) (u 1) (u 2)
      map_update_add' := by
        intro inst v i x y
        have hi : inst = ch26CEFin3DecEq := Subsingleton.elim _ _
        subst inst
        fin_cases i
        · simp [ce2Scalar,Function.update,br_add_left (G := G),pair_add_left,pair_add_right]
          ring
        · simp [ce2Scalar,Function.update,br_add_left (G := G),br_add_right (G := G),pair_add_left,pair_add_right]
          ring
        · simp [ce2Scalar,Function.update,br_add_right (G := G),pair_add_left,pair_add_right]
          ring
      map_update_smul' := by
        intro inst v i r x
        have hi : inst = ch26CEFin3DecEq := Subsingleton.elim _ _
        subst inst
        fin_cases i
        · simp [ce2Scalar,Function.update,br_smul_left (G := G),pair_smul_left,pair_smul_right,smul_eq_mul]
          ring
        · simp [ce2Scalar,Function.update,br_smul_left (G := G),br_smul_right (G := G),pair_smul_left,pair_smul_right,smul_eq_mul]
          ring
        · simp [ce2Scalar,Function.update,br_smul_right (G := G),pair_smul_left,pair_smul_right,smul_eq_mul]
          ring
      map_eq_zero_of_eq' := by
        intro v i j h hij
        have h01 (hv : v 0 = v 1) : ce2Scalar (G := G) a (v 0) (v 1) (v 2) = 0 := by
          simp [ce2Scalar,hv,br_self (G := G),pair_zero_left]
        have h12 (hv : v 1 = v 2) : ce2Scalar (G := G) a (v 0) (v 1) (v 2) = 0 := by
          simp [ce2Scalar,hv,br_self (G := G),pair_zero_left]
        have h02 (hv : v 0 = v 2) : ce2Scalar (G := G) a (v 0) (v 1) (v 2) = 0 := by
          simp only [ce2Scalar,hv,br_self (G := G),pair_zero_left,add_zero]
          rw [br_swap (G := G) (v 1) (v 2),pair_neg_left]
          ring
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact h01 h
        · exact h02 h
        · exact h01 h.symm
        · exact False.elim (hij rfl)
        · exact h12 h
        · exact h02 h.symm
        · exact h12 h.symm
        · exact False.elim (hij rfl) }
  cont := by
    have hB (i j : Fin 3) : Continuous (fun v : Fin 3 → D => br (G := G) (v i) (v j)) := by
      have hi : Continuous (fun v : Fin 3 → D => v i) := continuous_apply i
      have hj : Continuous (fun v : Fin 3 → D => v j) := continuous_apply j
      rw [show (fun v : Fin 3 → D => br (G := G) (v i) (v j)) =
          fun v => (connectionAdjointDifferential (G := G) (v i)) (v j) by
        funext v
        exact (connectionAdjointDifferential_eq_lieBracketAtUnit (G := G) (v i) (v j)).symm]
      exact ((connectionAdjointDifferential (G := G)).continuous.comp hi).clm_apply hj
    have ht (i j k : Fin 3) : Continuous (fun v : Fin 3 → D =>
        ap a (br (G := G) (v i) (v j)) (v k)) := by
      apply a.cont.comp
      apply continuous_pi
      intro l; fin_cases l
      · exact hB i j
      · exact continuous_apply k
    exact ((ht 0 1 2).neg.add (ht 0 2 1)).sub (ht 1 2 0)

/-- The actual degree-two CE operator into continuous alternating three-cochains. -/
def nativeCETwo (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [LieGroup 𝓘(ℝ,D) ∞ G] : Ch26ChevalleyCochain D 2 →ₗ[ℝ] Ch26ChevalleyCochain D 3 where
  toFun := twoDiffCAM (G := G)
  map_add' a b := by
    ext v
    change ce2Scalar (G := G) (a+b) (v 0) (v 1) (v 2) =
      ce2Scalar (G := G) a (v 0) (v 1) (v 2) + ce2Scalar (G := G) b (v 0) (v 1) (v 2)
    simp only [ce2Scalar,ap,ContinuousAlternatingMap.add_apply]
    ring
  map_smul' r a := by
    ext v
    change ce2Scalar (G := G) (r • a) (v 0) (v 1) (v 2) =
      r * ce2Scalar (G := G) a (v 0) (v 1) (v 2)
    simp only [ce2Scalar,ap,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring

private theorem sole_index {s : Finset (Fin 3)} {j : Fin 3} (h : s.card = 1)
    (i : Fin 1) (hs : s = {j}) : s.orderEmbOfFin h i = j := by
  exact Finset.mem_singleton.mp (hs ▸ Finset.orderEmbOfFin_mem s h i)

theorem nativeCETwo_formula (a : Ch26ChevalleyCochain D 2) (v : Fin 3 → D) :
    nativeCETwo G a v = ch26ChevalleyEvalSucc (G := G) 1 a v := by
  change ce2Scalar (G := G) a (v 0) (v 1) (v 2) = _
  simp [ce2Scalar,ap,br,ch26ChevalleyEvalSucc,Fin.sum_univ_three]
  norm_num
  congr 4 <;> funext i <;> fin_cases i
  all_goals first | rfl | (change v _ = v _; congr 1; symm; apply sole_index; decide)

#print axioms nativeCETwo
#print axioms nativeCETwo_formula

/-- Constants have zero CE differential, corresponding to the empty sum. -/
def nativeCEZero : Ch26ChevalleyCochain D 0 →ₗ[ℝ] Ch26ChevalleyCochain D 1 := 0

/-- The literal operator on one-cochains agrees with any full realization
of the printed formula, without using its square-zero field. -/
theorem nativeCEOne_eq_realization (δ : Ch26ChevalleyDifferential (D := D) G) :
    nativeCEOne G = δ.d 1 := by
  ext a v
  rw [nativeCEOne_formula,δ.formula_succ 0]

theorem nativeCETwo_eq_realization (δ : Ch26ChevalleyDifferential (D := D) G) :
    nativeCETwo G = δ.d 2 := by
  ext a v
  rw [nativeCETwo_formula,δ.formula_succ 1]

#print axioms nativeCEZero
#print axioms nativeCEOne_eq_realization
#print axioms nativeCETwo_eq_realization
end CannasHarness.Smooth.Ch26CEH1
