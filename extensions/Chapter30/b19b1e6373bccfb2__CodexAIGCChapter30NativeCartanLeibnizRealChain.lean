import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizRealCochains

/-! Actual real Cartan chain comparison. This identifies polynomial
cochains made from the genuine invariant forms, not a supplied model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2000000

noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Coeffs
variable {R A V : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

theorem coeffMap_apply_point (f : A →ₗ[R] V) (p : PolyCoeff A) (n : ℕ) :
    coeffMap f p n = f (p n) := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro p q hp hq
    simp [hp,hq]
  · intro m x
    by_cases e : n=m
    · subst m; simp
    · simp [Finsupp.single_eq_of_ne e]

theorem mulXL_apply_zero (p : PolyCoeff A) : mulXL (R := R) p 0 = 0 := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro p q hp hq; simp [hp,hq]
  · intro m x; simp

theorem mulXL_apply_succ (p : PolyCoeff A) (n : ℕ) : mulXL (R := R) p (n+1) = p n := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro p q hp hq; simp [hp,hq]
  · intro m x; simp [Finsupp.single_apply]

/-- Apply a linear coefficient splitting to two genuine finitely
supported polynomial families. -/
def splitPolyEquiv (e : (A × A) ≃ₗ[R] V) : SplitCartan A ≃ₗ[R] PolyCoeff V where
  toFun p := Finsupp.zipWith (fun x y => e (x,y)) (by simp) p.1 p.2
  invFun p := (coeffMap (LinearMap.fst R A A ∘ₗ e.symm.toLinearMap) p,
    coeffMap (LinearMap.snd R A A ∘ₗ e.symm.toLinearMap) p)
  left_inv p := by
    apply Prod.ext <;> ext n <;> simp [coeffMap_apply_point]
  right_inv p := by
    ext n
    simp [coeffMap_apply_point]
  map_add' p q := by
    ext n
    exact e.map_add (p.1 n,p.2 n) (q.1 n,q.2 n)
  map_smul' r p := by
    ext n
    exact e.map_smul r (p.1 n,p.2 n)

theorem splitPolyEquiv_apply_point (e : (A × A) ≃ₗ[R] V) (p : SplitCartan A) (n : ℕ) :
    splitPolyEquiv e p n = e (p.1 n,p.2 n) := rfl

end Coeffs

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
  {a : NativeCircleAction E M}

variable (P : NativeCircleProjection (F := F) a B) (H : P.SectionsSmoothOnOpen)
  (θ : NativeCircleConnection a)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeThetaWedgeZero (k : ℕ) : θ.wedge (0 : Form E M k) = 0 :=
  (nativeTensorWedgeOneLinear (k := k) θ.oneForm).map_zero

theorem nativeRealSplitFamily_d (u v : RealFormFamily F B) :
    invariantFamilyD (nativeRealSplitFamily P H θ (u,v)) =
      nativeRealSplitFamily P H θ (realFormFamilyD u + realPrincipalCurvature P H θ v, -realFormFamilyD v) := by
  funext n
  apply Subtype.ext
  cases n with
  | zero =>
    rw [nativeRealSplitFamily_zero]
    let pb := nativeTensorPullbackLinear (E := E) (F := F) (k := 0) P.proj
    change (0 : Form E M 0) = pb ((0 : Form F B 0) + 0)
    rw [add_zero, map_zero]
  | succ n =>
    cases n with
    | zero =>
      change (((nativeRealSplitFamily P H θ (u,v)) 0).val.exteriorDerivative) =
        ((nativeRealSplitFamily P H θ (_, _)) 1).val
      rw [nativeRealSplitFamily_zero, nativeRealSplitFamily_succ]
      have hv : ((-realFormFamilyD v) 0).val = 0 := by
        change -(0 : Form F B 0) = 0
        exact neg_zero
      rw [hv]
      have hp0 : Form.pullback (E := E) P.proj (0 : Form F B 0) = 0 :=
        (nativeTensorPullbackLinear (E := E) (F := F) (k := 0) P.proj).map_zero
      rw [hp0, nativeThetaWedgeZero θ, add_zero]
      have h₁ : ((realFormFamilyD u + realPrincipalCurvature P H θ v) 1).val = (u 0).val.exteriorDerivative :=
        add_zero _
      rw [h₁, nativeExteriorDerivative_pullback _ (u 0).property P.smooth]
    | succ k =>
      change (((nativeRealSplitFamily P H θ (u,v)) (k+1)).val.exteriorDerivative) =
        ((nativeRealSplitFamily P H θ (_, _)) (k+2)).val
      rw [nativeRealSplitFamily_succ, nativeRealSplitFamily_succ]
      let α := (u (k+1)).val
      let β := (v k).val
      let Fω := P.descendedCurvature θ
      let pb {j : ℕ} := nativeTensorPullbackLinear (E := E) (F := F) (k := j) P.proj
      let W {j : ℕ} := nativeTensorWedgeOneLinear (k := j) θ.oneForm
      change (pb α + W (pb β)).exteriorDerivative =
        pb (α.exteriorDerivative + formWedgeTwo Fω β) + W (pb (-β.exteriorDerivative))
      have h := congrArg Prod.fst (nativePrincipalCartanMonomial P θ 0 α β (u (k+1)).property (v k).property)
      have hh := congrArg (fun p : PolyCoeff (Form E M (k+2)) => p 0) h
      change (Finsupp.single 0 (pb α + W (pb β)).exteriorDerivative : PolyCoeff (Form E M (k+2))) 0 =
        (Finsupp.single 0 (pb (α.exteriorDerivative + formWedgeTwo Fω β) -
          W (pb β.exteriorDerivative)) : PolyCoeff (Form E M (k+2))) 0 at hh
      simp only [Finsupp.single_eq_same] at hh
      rw [map_neg, map_neg, ← sub_eq_add_neg]
      exact hh

theorem nativeRealSplitFamily_insert (u v : RealFormFamily F B) :
    invariantFamilyInsertion (nativeRealSplitFamily P H θ (u,v)) =
      nativeRealSplitFamily P H θ (v,0) := by
  funext n
  apply Subtype.ext
  have hp0 {j : ℕ} : Form.pullback (E := E) P.proj (0 : Form F B j) = 0 :=
    (nativeTensorPullbackLinear (E := E) (F := F) (k := j) P.proj).map_zero
  have hI : a.insert ((nativeRealSplitFamily P H θ (u,v) (n+1)).val) =
      Form.pullback (E := E) P.proj (v n).val := by
    rw [nativeRealSplitFamily_succ]
    have h := congrArg Prod.snd (nativePrincipalCartanMonomial P θ 0 (u (n+1)).val (v n).val
      (u (n+1)).property (v n).property)
    have h' := congrArg (fun p : PolyCoeff (Form E M n) => p 1) h
    change (Finsupp.single 1 (-a.insert (Form.pullback (E := E) P.proj (u (n+1)).val +
          θ.wedge (Form.pullback P.proj (v n).val))) : PolyCoeff (Form E M n)) 1 =
        (Finsupp.single 1 (-Form.pullback (E := E) P.proj (v n).val) : PolyCoeff (Form E M n)) 1 at h'
    simp only [Finsupp.single_eq_same] at h'
    exact neg_injective h'
  change a.insert ((nativeRealSplitFamily P H θ (u,v) (n+1)).val) =
    (nativeRealSplitFamily P H θ (v,0) n).val
  rw [hI]
  cases n with
  | zero => rw [nativeRealSplitFamily_zero]
  | succ k =>
    rw [nativeRealSplitFamily_succ]
    change _ = _ + θ.wedge (Form.pullback (E := E) P.proj (0 : Form F B k))
    rw [hp0, nativeThetaWedgeZero θ, add_zero]

/-- Literal finite-polynomial cochains in the supplied principal bundle. -/
def nativeRealCartanSplitEquiv :
    SplitCartan (RealFormFamily F B) ≃ₗ[ℝ] PolyCoeff (InvariantRealFormFamily a) :=
  splitPolyEquiv (nativeRealSplitFamilyEquiv P H θ)

/-- Genuine chain conjugacy to the proved polynomial split model. -/
theorem nativeRealCartanSplit_chain (p : SplitCartan (RealFormFamily F B)) :
    nativeRealCartanD (nativeRealCartanSplitEquiv P H θ p) =
      nativeRealCartanSplitEquiv P H θ (splitD realFormFamilyD (realPrincipalCurvature P H θ) p) := by
  rcases p with ⟨f,g⟩
  let L := nativeRealSplitFamily P H θ
  have hcoef (p : SplitCartan (RealFormFamily F B)) (n : ℕ) :
    nativeRealCartanSplitEquiv P H θ p n = L (p.1 n,p.2 n) := rfl
  apply Finsupp.ext
  intro n
  rw [hcoef, splitD_apply]
  change (coeffMap invariantFamilyD (nativeRealCartanSplitEquiv P H θ (f,g))) n -
    (mulXL (R := ℝ) (coeffMap invariantFamilyInsertion (nativeRealCartanSplitEquiv P H θ (f,g)))) n =
    L ((coeffMap realFormFamilyD f - xSubCurvature (realPrincipalCurvature P H θ) g) n,
      (-coeffMap realFormFamilyD g) n)
  rw [coeffMap_apply_point, hcoef]
  simp only [xSubCurvature, LinearMap.sub_apply, Finsupp.sub_apply, Finsupp.neg_apply, coeffMap_apply_point]
  have hDF (u v : RealFormFamily F B) : invariantFamilyD (L (u,v)) =
      L (realFormFamilyD u + realPrincipalCurvature P H θ v, -realFormFamilyD v) :=
    nativeRealSplitFamily_d P H θ u v
  have hIF (u v : RealFormFamily F B) : invariantFamilyInsertion (L (u,v)) = L (v,0) :=
    nativeRealSplitFamily_insert P H θ u v
  rw [hDF]
  cases n with
  | zero =>
    rw [mulXL_apply_zero, mulXL_apply_zero, sub_zero, zero_sub, sub_neg_eq_add]
  | succ n =>
    rw [mulXL_apply_succ, mulXL_apply_succ, coeffMap_apply_point, hcoef, hIF,
      ← map_sub]
    congr 1
    apply Prod.ext
    · change _ + _ - _ = _ - (_ - _)
      abel
    · change _ - 0 = _
      rw [sub_zero]

include P H θ in
/-- The kernel/range Cartan proof holds on actual invariant real
form-polynomials. No Cartan nilpotence axiom is assumed. -/
theorem nativeRealCartanD_squared (p : PolyCoeff (InvariantRealFormFamily a)) :
    nativeRealCartanD (nativeRealCartanD p) = 0 := by
  let L := nativeRealCartanSplitEquiv P H θ
  obtain ⟨q,rfl⟩ := L.surjective p
  rw [nativeRealCartanSplit_chain, nativeRealCartanSplit_chain,
    splitD_squared _ _ realFormFamilyD_squared (realPrincipalCurvature_commutes P H θ), map_zero]

end CannasHarness.Smooth.Ch30CartanPrincipal
