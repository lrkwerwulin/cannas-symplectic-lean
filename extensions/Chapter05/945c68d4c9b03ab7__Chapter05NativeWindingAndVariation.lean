import CannasHarness.Chapter05NativeRelativeAngleLift

/-! Actual real lifted endpoint variation and the integer winding of a
closed circle path, with uniqueness, concatenation, and homotopy
invariance. The input relative lift was constructed by finite sums,
not supplied as an index premise. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeWindingAndVariation
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift

def angularSlice {Y : Type*} [TopologicalSpace Y] (C : C(I × I, Y)) (t : I) : C(I, Y) :=
  C.comp ⟨fun s => (t, s), continuous_const.prodMk continuous_id⟩

theorem relative_angle_path_lift (γ : C(I, TurnCircle)) :
    ∃ L : C(I, ℝ), L 0 = 0 ∧ (∀ s, ((L s : ℝ) : TurnCircle) = γ s - γ 0) := by
  let C : C(I × I, TurnCircle) := γ.comp ⟨Prod.snd, continuous_snd⟩
  obtain ⟨L, h0, hL⟩ := relative_angle_family_lift C
  exact ⟨angularSlice L 0, h0 0, hL 0⟩

def relativePathAngle (γ : C(I, TurnCircle)) : C(I, ℝ) :=
  (relative_angle_path_lift γ).choose

theorem relativePathAngle_zero (γ : C(I, TurnCircle)) : relativePathAngle γ 0 = 0 :=
  (relative_angle_path_lift γ).choose_spec.1

theorem relativePathAngle_projects (γ : C(I, TurnCircle)) (s : I) :
    ((relativePathAngle γ s : ℝ) : TurnCircle) = γ s - γ 0 :=
  (relative_angle_path_lift γ).choose_spec.2 s

theorem relativePathAngle_unique (γ : C(I, TurnCircle)) (L : C(I, ℝ)) (h0 : L 0 = 0)
    (hL : ∀ s, ((L s : ℝ) : TurnCircle) = γ s - γ 0) :
    L = relativePathAngle γ := by
  apply DFunLike.ext
  intro s
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    L.continuous (relativePathAngle γ).continuous
      (funext fun u => (hL u).trans (relativePathAngle_projects γ u).symm)
      0 (h0.trans (relativePathAngle_zero γ).symm)
  exact congrFun h s

def angularVariation (γ : C(I, TurnCircle)) : ℝ := relativePathAngle γ 1

theorem angularVariation_projects (γ : C(I, TurnCircle)) :
    ((angularVariation γ : ℝ) : TurnCircle) = γ 1 - γ 0 :=
  relativePathAngle_projects γ 1

private theorem variation_of_family_lift_at (C : C(I × I, TurnCircle)) (L : C(I × I, ℝ))
    (h0 : ∀ t, L (t, 0) = 0)
    (hL : ∀ t s, ((L (t, s) : ℝ) : TurnCircle) = C (t, s) - C (t, 0)) (t : I) :
    angularVariation (angularSlice C t) = L (t, 1) := by
  have h := relativePathAngle_unique (angularSlice C t) (angularSlice L t) (h0 t) (hL t)
  exact (congrArg (fun g : C(I, ℝ) => g 1) h).symm

theorem angularVariation_family_constant_difference (C : C(I × I, TurnCircle))
    (h : ∀ t, C (t, 1) - C (t, 0) = C (0, 1) - C (0, 0)) (t u : I) :
    angularVariation (angularSlice C t) = angularVariation (angularSlice C u) := by
  obtain ⟨L, h0, hL⟩ := relative_angle_family_lift C
  rw [variation_of_family_lift_at C L h0 hL, variation_of_family_lift_at C L h0 hL]
  exact (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    (fun a b => (hL a 1).trans ((h a).trans ((h b).symm.trans (hL b 1).symm))) t u

def pathCM {Y : Type*} [TopologicalSpace Y] {a b : Y} (γ : Path a b) : C(I, Y) :=
  ⟨γ, γ.continuous⟩

theorem angularVariation_trans {a b c : TurnCircle} (P : Path a b) (Q : Path b c) :
    angularVariation (pathCM (P.trans Q)) =
      angularVariation (pathCM P) + angularVariation (pathCM Q) := by
  let p := relativePathAngle (pathCM P)
  let q := relativePathAngle (pathCM Q)
  let P' : Path (0 : ℝ) (p 1) :=
    { toFun := p
      continuous_toFun := p.continuous
      source' := relativePathAngle_zero (pathCM P)
      target' := rfl }
  let Q' : Path (p 1) (p 1 + q 1) :=
    { toFun := fun t => p 1 + q t
      continuous_toFun := continuous_const.add q.continuous
      source' := by rw [show q 0 = 0 from relativePathAngle_zero (pathCM Q), add_zero]
      target' := rfl }
  have hLp : ∀ t, (((P'.trans Q') t : ℝ) : TurnCircle) = (P.trans Q) t - (P.trans Q) 0 := by
    intro t
    rw [(P.trans Q).source, Path.trans_apply, Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht, dif_pos ht]
      let u : I := ⟨2 * (t : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
      change ((p u : ℝ) : TurnCircle) = P u - a
      exact (relativePathAngle_projects (pathCM P) u).trans
        (congrArg (fun v : TurnCircle => P u - v) P.source)
    · rw [dif_neg ht, dif_neg ht]
      let u : I := ⟨2 * (t : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
      change ((p 1 + q u : ℝ) : TurnCircle) = Q u - a
      have hp1 : ((p 1 : ℝ) : TurnCircle) = b - a :=
        (relativePathAngle_projects (pathCM P) 1).trans (by
          change P 1 - P 0 = b - a
          rw [P.source, P.target])
      have hqu : ((q u : ℝ) : TurnCircle) = Q u - b :=
        (relativePathAngle_projects (pathCM Q) u).trans
          (congrArg (fun v : TurnCircle => Q u - v) Q.source)
      rw [AddCircle.coe_add, hp1, hqu]
      abel
  have h0 : pathCM (P'.trans Q') 0 = 0 := (P'.trans Q').source
  have h := relativePathAngle_unique (pathCM (P.trans Q)) (pathCM (P'.trans Q')) h0 hLp
  exact (congrArg (fun F : C(I, ℝ) => F 1) h).symm.trans (P'.trans Q').target

theorem winding_integer_exists (γ : C(I, TurnCircle)) (h : γ 0 = γ 1) :
    ∃ k : ℤ, (k : ℝ) = angularVariation γ := by
  have hc := angularVariation_projects γ
  rw [← h, sub_self] at hc
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc
  exact ⟨k, by simpa only [zsmul_eq_mul, mul_one] using hk⟩

def nativeWinding (γ : C(I, TurnCircle)) (h : γ 0 = γ 1) : ℤ :=
  (winding_integer_exists γ h).choose

theorem nativeWinding_cast (γ : C(I, TurnCircle)) (h : γ 0 = γ 1) :
    (nativeWinding γ h : ℝ) = angularVariation γ :=
  (winding_integer_exists γ h).choose_spec

theorem nativeWinding_family_invariant (C : C(I × I, TurnCircle))
    (h : ∀ t, C (t, 0) = C (t, 1)) (t u : I) :
    nativeWinding (angularSlice C t) (h t) = nativeWinding (angularSlice C u) (h u) := by
  have hv := angularVariation_family_constant_difference C (by intro t; rw [h t, h 0, sub_self, sub_self]) t u
  have hz := (nativeWinding_cast (angularSlice C t) (h t)).trans
    (hv.trans (nativeWinding_cast (angularSlice C u) (h u)).symm)
  exact_mod_cast hz

theorem angularVariation_const (a : TurnCircle) : angularVariation (.const I a) = 0 := by
  have h := relativePathAngle_unique (.const I a) (.const I 0) rfl (by simp)
  exact (congrArg (fun C : C(I, ℝ) => C 1) h).symm

#print axioms relativePathAngle_unique
#print axioms angularVariation_family_constant_difference
#print axioms angularVariation_trans
#print axioms winding_integer_exists
#print axioms nativeWinding_family_invariant
#print axioms angularVariation_const
end CannasHarness.Ch05NativeWindingAndVariation
