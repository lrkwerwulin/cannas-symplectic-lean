import CannasHarness.Chapter30ActualNativePullbackAlgebra
import CannasHarness.Chapter30ActualParametricPencilNondegeneracy

/-! The actual closed spacetime form made from the native relative
primitive: pr*σ + d(s pr*P). The literal whole-product evaluation
incorporates both mixed terms, not only each time slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativePullback Ch16LocalExteriorCalculus

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,E×ℝ)

local instance (priority := 10) spacetimeProductChart : ChartedSpace (E×ℝ) (M×ℝ) :=
  prodChartedSpace E M ℝ ℝ
local instance spacetimeProductManifold : IsManifold IP ∞ (M×ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IE IR) ∞ (M×ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem spacetime_pr_smooth : ContMDiff IP IE ∞ (Prod.fst : M×ℝ→M) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_fst

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem spacetime_clock_smooth : ContMDiff IP IR ∞ (Prod.snd : M×ℝ→ℝ) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem spacetime_pr_eval₁ (P : Form E M 1) (q : M×ℝ) (u : E×ℝ) :
    Form.eval₁ (Form.pullback (Prod.fst : M×ℝ→M) P : Form (E×ℝ) (M×ℝ) 1) q u=
      Form.eval₁ P q.1 u.1 := by
  rw [actual_native_form_eval₁_pullback]
  rw [modelWithCornersSelf_prod,mfderiv_fst]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem spacetime_pr_eval₂ (A : Form E M 2) (q : M×ℝ) (u v : E×ℝ) :
    Form.eval₂ (Form.pullback (Prod.fst : M×ℝ→M) A : Form (E×ℝ) (M×ℝ) 2) q u v=
      Form.eval₂ A q.1 u.1 v.1 := by
  rw [actual_native_form_eval₂_pullback]
  rw [modelWithCornersSelf_prod,mfderiv_fst]
  rfl

/-- Written as subtraction of the exact negative, so the closedness
directly uses the native exact-form and subtraction calculus. -/
def actualNativeMoserSpacetimeForm (σ : Form E M 2) (P : Form E M 1) : Form (E×ℝ) (M×ℝ) 2 :=
  Form.pullback (Prod.fst : M×ℝ→M) σ -
    Form.exteriorDerivative (fun q : M×ℝ => -q.2 • (Form.pullback (Prod.fst : M×ℝ→M) P :
      Form (E×ℝ) (M×ℝ) 1) q)

variable [FiniteDimensional ℝ E]

theorem actual_native_moser_spacetime_smooth_closed
    (σ : Form E M 2) (hσ : σ.IsSmooth) (hσc : σ.IsClosed) (P : Form E M 1) (hP : P.IsSmooth) :
    (actualNativeMoserSpacetimeForm σ P).IsSmooth ∧ (actualNativeMoserSpacetimeForm σ P).IsClosed := by
  let B : Form (E×ℝ) (M×ℝ) 2 := Form.pullback (Prod.fst : M×ℝ→M) σ
  let A : Form (E×ℝ) (M×ℝ) 1 := Form.pullback (Prod.fst : M×ℝ→M) P
  let W : Form (E×ℝ) (M×ℝ) 1 := fun q => -q.2 • A q
  have hB : B.IsSmooth := native_pullback_smooth _ spacetime_pr_smooth σ hσ
  have hBc : B.IsClosed := native_pullback_closed _ spacetime_pr_smooth σ hσ hσc
  have hA : A.IsSmooth := native_pullback_smooth _ spacetime_pr_smooth P hP
  have hW : W.IsSmooth := actual_native_scalar_form_smooth (fun q : M×ℝ => -q.2)
    spacetime_clock_smooth.neg A hA
  exact actual_native_form_sub_smooth_closed B (Form.exteriorDerivative W)
    hB (exteriorDerivative_isSmooth W hW) hBc (exteriorDerivative_isClosed W hW)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actual_native_negative_clock_jet (q : M×ℝ) (v : E×ℝ) :
    (show ℝ from mfderiv IP IR (fun q : M×ℝ => -q.2) q v)=-v.2 := by
  rw [modelWithCornersSelf_prod]
  let S : (E×ℝ)→L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  have hs : HasMFDerivAt (ModelWithCorners.prod IE IR) IR (Prod.snd : M×ℝ→ℝ) q S := hasMFDerivAt_snd q
  have hN : HasMFDerivAt IR IR (fun r : ℝ => -r) q.2 (-ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id q.2).neg).hasMFDerivAt
  have hC : HasMFDerivAt (ModelWithCorners.prod IE IR) IR (fun x : M×ℝ => -x.2) q
      ((-ContinuousLinearMap.id ℝ ℝ).comp S) := hN.comp q hs
  exact congrArg (fun D : (E×ℝ)→L[ℝ] ℝ => D v) hC.mfderiv

theorem actual_native_moser_spacetime_eval
    (Γ σ : Form E M 2) (P : Form E M 1) (hP : P.IsSmooth)
    (hExact : Form.exteriorDerivative P=Γ-σ) (q : M×ℝ) (u v : E×ℝ) :
    Form.eval₂ (actualNativeMoserSpacetimeForm σ P) q u v=
      Form.eval₂ (actualNativeCouplingAffine Γ σ (1-q.2)) q.1 u.1 v.1+
        u.2*Form.eval₁ P q.1 v.1-v.2*Form.eval₁ P q.1 u.1 := by
  let A : Form (E×ℝ) (M×ℝ) 1 := Form.pullback (Prod.fst : M×ℝ→M) P
  let W : Form (E×ℝ) (M×ℝ) 1 := fun q => -q.2 • A q
  have hA : A.IsSmooth := native_pullback_smooth _ spacetime_pr_smooth P hP
  have hDA : Form.exteriorDerivative A=
      Form.pullback (Prod.fst : M×ℝ→M) (Form.exteriorDerivative P) :=
    actual_native_form_exterior_pullback _ spacetime_pr_smooth P hP
  change Form.eval₂ (Form.pullback (Prod.fst : M×ℝ→M) σ : Form (E×ℝ) (M×ℝ) 2) q u v-
    Form.eval₂ (Form.exteriorDerivative W) q u v=_
  rw [spacetime_pr_eval₂,actual_native_scalar_one_form_exterior_eval _ spacetime_clock_smooth.neg A hA,
    hDA,spacetime_pr_eval₂,hExact,actual_native_negative_clock_jet,actual_native_negative_clock_jet]
  have hQ (d : E×ℝ) : Form.eval₁ A q d=Form.eval₁ P q.1 d.1 := spacetime_pr_eval₁ P q d
  rw [hQ,hQ]
  change Form.eval₂ σ q.1 u.1 v.1-
      (-q.2*(Form.eval₂ Γ q.1 u.1 v.1-Form.eval₂ σ q.1 u.1 v.1)+
        -u.2*Form.eval₁ P q.1 v.1- -v.2*Form.eval₁ P q.1 u.1)=
    ((1-(1-q.2))*Form.eval₂ Γ q.1 u.1 v.1+
      (1-q.2)*Form.eval₂ σ q.1 u.1 v.1)+u.2*Form.eval₁ P q.1 v.1-v.2*Form.eval₁ P q.1 u.1
  ring

theorem actual_native_moser_spacetime_null_of_signed_equation
    (Γ σ : Form E M 2) (P : Form E M 1) (hP : P.IsSmooth)
    (hExact : Form.exteriorDerivative P=Γ-σ)
    (p : M) (s : ℝ) (Y : E)
    (hY : ∀ v : E, Form.eval₂ (actualNativeCouplingAffine Γ σ (1-s)) p Y v=-Form.eval₁ P p v)
    (hSelf : Form.eval₁ P p Y=0) (u : E×ℝ) :
    Form.eval₂ (actualNativeMoserSpacetimeForm σ P) (p,s) (Y,1) u=0 := by
  rw [actual_native_moser_spacetime_eval Γ σ P hP hExact]
  change Form.eval₂ (actualNativeCouplingAffine Γ σ (1-s)) p Y u.1+
    (1:ℝ)*Form.eval₁ P p u.1-u.2*Form.eval₁ P p Y=0
  rw [hY,hSelf,one_mul,mul_zero,sub_zero,neg_add_cancel]

theorem actual_native_moser_spacetime_slice
    (Γ σ : Form E M 2) (P : Form E M 1) (hP : P.IsSmooth)
    (hExact : Form.exteriorDerivative P=Γ-σ) (s : ℝ) :
    (Form.pullback (fun p : M => (p,s)) (actualNativeMoserSpacetimeForm σ P) : Form E M 2)=
      actualNativeCouplingAffine Γ σ (1-s) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  change Form.eval₂ (Form.pullback (fun p : M => (p,s)) (actualNativeMoserSpacetimeForm σ P) :
    Form E M 2) p (v 0) (v 1)=Form.eval₂ (actualNativeCouplingAffine Γ σ (1-s)) p (v 0) (v 1)
  rw [actual_native_form_eval₂_pullback]
  have hj : (show E→L[ℝ] (E×ℝ) from mfderiv IE IP (fun p : M => (p,s)) p)=
      ContinuousLinearMap.inl ℝ E ℝ := by
    rw [modelWithCornersSelf_prod]; exact mfderiv_prod_left
  rw [hj,actual_native_moser_spacetime_eval Γ σ P hP hExact]
  change Form.eval₂ (actualNativeCouplingAffine Γ σ (1-s)) p (v 0) (v 1)+0*_-0*_=_
  rw [zero_mul,zero_mul,add_zero,sub_zero]

#print axioms actual_native_moser_spacetime_smooth_closed
#print axioms actual_native_moser_spacetime_eval
#print axioms actual_native_moser_spacetime_null_of_signed_equation
#print axioms actual_native_moser_spacetime_slice
end CannasHarness.Smooth.Ch30ActualCircleCoupling
