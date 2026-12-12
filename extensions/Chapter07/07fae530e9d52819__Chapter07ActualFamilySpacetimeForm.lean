import CannasHarness.Chapter30ActualNativeClosedSpacetimeForm
import CannasHarness.Chapter07ActualManifoldTimeDerivative

/-! The horizontal lift of an arbitrary jointly smooth native
one-form family to the actual product with time. True product-chart
tangent derivatives give its smoothness. The genuine closed native
spacetime form has the right restriction on every original slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualFamilySpacetimeForm
open Ch30ActualCircleCoupling Ch27NativePullback Ch16LocalExteriorCalculus
open Ch07ActualManifoldTimeDerivative
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "N" => (M×ℝ)
local notation "A₀" k => (E [⋀^Fin k]→L[ℝ]ℝ)
local notation "B₀" k => ((E×ℝ) [⋀^Fin k]→L[ℝ]ℝ)
local instance (priority:=10) moserFamilyProductChart : ChartedSpace (E×ℝ) N :=
  prodChartedSpace E M ℝ ℝ
local instance moserFamilyProductManifoldProd : IsManifold IP ∞ N := inferInstance
local instance moserFamilyProductManifold : IsManifold IF ∞ N := by
  have h : IsManifold IP ∞ N := moserFamilyProductManifoldProd
  rw [modelWithCornersSelf_prod]
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] [NormedSpace ℝ E] in
theorem native_family_spacetime_chart (q : N) :
    chartAt (E×ℝ) q=(chartAt E q.1).prod (OpenPartialHomeomorph.refl ℝ) := by
  rw [prodChartedSpace_chartAt,chartAt_self_eq]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [NormedSpace ℝ E] in
theorem native_family_spacetime_chart_target (q : N) :
    (chartAt (E×ℝ) q).target=(chartAt E q.1).target×ˢuniv := by
  rw [native_family_spacetime_chart]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_family_spacetime_pr_smooth : ContMDiff IF IE ∞ (Prod.fst : N→M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_family_spacetime_slice_smooth (t : ℝ) : ContMDiff IE IF ∞ (fun p : M=>(p,t)) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

theorem native_family_spacetime_inverse_chart_pr_jet (q : N) {z : E×ℝ}
    (hz : z∈(chartAt (E×ℝ) q).target) :
    let P := ContinuousLinearMap.fst ℝ E ℝ
    P.comp (show (E×ℝ)→L[ℝ](E×ℝ) from mfderiv IF IF (chartAt (E×ℝ) q).symm z) =
      (show E→L[ℝ]E from mfderiv IE IE (chartAt E q.1).symm z.1).comp P := by
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let c := chartAt E q.1
  let C := chartAt (E×ℝ) q
  have he : (Prod.fst : N→M) ∘ C.symm = c.symm ∘ (Prod.fst : E×ℝ→E) := by
    unfold C
    rw [native_family_spacetime_chart]
    rfl
  have hy : z.1∈c.target := by
    rw [native_family_spacetime_chart_target] at hz
    exact hz.1
  have hC := ((mdifferentiable_chart (I:=IF) q).mdifferentiableAt_symm hz).hasMFDerivAt
  have hc := ((mdifferentiable_chart (I:=IE) q.1).mdifferentiableAt_symm hy).hasMFDerivAt
  have hL : HasMFDerivAt IF IE (Prod.fst : N→M) (C.symm z) P := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst _
  have hR : HasMFDerivAt IF IE (Prod.fst : E×ℝ→E) z P := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst _
  calc
    _=mfderiv IF IE ((Prod.fst : N→M) ∘ C.symm) z := (hL.comp z hC).mfderiv.symm
    _=_ := by rw [he]; exact (hc.comp z hR).mfderiv

/-- Horizontal lift at the very same time. No product chart equation
is assumed and no alternative manifold is substituted. -/
def nativeFamilyHorizontalLift {k : ℕ} (a : ℝ→Form E M k) : Form (E×ℝ) N k :=
  fun q=>(a q.2 q.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ)

theorem native_family_horizontal_lift_chart {k : ℕ} (a : ℝ→Form E M k) (q : N)
    {z : E×ℝ} (hz : z∈(chartAt (E×ℝ) q).target) :
    (nativeFamilyHorizontalLift a).inChart q z =
      ((a z.2).inChart q.1 z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ) := by
  let c := chartAt E q.1
  let C := chartAt (E×ℝ) q
  let P := ContinuousLinearMap.fst ℝ E ℝ
  have hP : (C.symm z).1=c.symm z.1 := by unfold C; rw [native_family_spacetime_chart]; rfl
  have hT : (C.symm z).2=z.2 := by unfold C; rw [native_family_spacetime_chart]; rfl
  have hJ := native_family_spacetime_inverse_chart_pr_jet q hz
  apply ContinuousAlternatingMap.ext
  intro vs
  change a (C.symm z).2 (C.symm z).1 (fun i=>P (mfderiv IF IF C.symm z (vs i)))=
    a z.2 (c.symm z.1) (fun i=>mfderiv IE IE c.symm z.1 (P (vs i)))
  rw [hP,hT]
  congr 1
  funext i
  exact congrArg (fun L : (E×ℝ)→L[ℝ]E=>L (vs i)) hJ

theorem native_family_horizontal_lift_smooth {k : ℕ} (a : ℝ→Form E M k)
    (ha : Form.IsSmoothFamily a univ) : (nativeFamilyHorizontalLift a).IsSmooth := by
  intro q
  let L : (A₀ k)→L[ℝ](B₀ k) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.fst ℝ E ℝ)
  let T : E×ℝ→ℝ×E := fun z=>(z.2,z.1)
  have hT : ContDiff ℝ ∞ T := contDiff_snd.prodMk contDiff_fst
  have hM : MapsTo T (chartAt (E×ℝ) q).target (univ×ˢ(chartAt E q.1).target) := by
    rw [native_family_spacetime_chart_target]
    exact fun z hz=>⟨hz.2,hz.1⟩
  have hs := L.contDiff.comp_contDiffOn ((ha q.1).comp hT.contDiffOn hM)
  exact hs.congr (fun z hz=>native_family_horizontal_lift_chart a q hz)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_family_horizontal_lift_slice {k : ℕ} (a : ℝ→Form E M k) (t : ℝ) :
    (Form.pullback (fun p : M=>(p,t)) (nativeFamilyHorizontalLift a) : Form E M k)=a t := by
  funext p
  have hj : (show E→L[ℝ](E×ℝ) from mfderiv IE IF (fun p : M=>(p,t)) p) =
      ContinuousLinearMap.inl ℝ E ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  apply ContinuousAlternatingMap.ext
  intro vs
  let D : E→L[ℝ](E×ℝ) := mfderiv IE IF (fun p : M=>(p,t)) p
  have hd : D=ContinuousLinearMap.inl ℝ E ℝ := hj
  change a t p (fun i=>(D (vs i)).1)=a t p vs
  rw [hd]
  rfl

def nativeFamilyMoserSpacetime (σ : Form E M 2) (a : ℝ→Form E M 1) : Form (E×ℝ) N 2 :=
  (Form.pullback (Prod.fst : N→M) σ : Form (E×ℝ) N 2)+Form.exteriorDerivative (nativeFamilyHorizontalLift a)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actual_sum_spacetime_smooth_closed (A B : Form (E×ℝ) N 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hcA : A.IsClosed) (hcB : B.IsClosed) :
    (A+B).IsSmooth ∧ (A+B).IsClosed := by
  have he (p : N) : (A+B).inChart p=A.inChart p+B.inChart p := by
    funext z
    ext v
    rfl
  constructor
  · intro p
    rw [he]
    exact (hA p).add (hB p)
  · intro p z hz
    rw [he,extDerivWithin_add ((chartAt (E×ℝ) p).open_target.uniqueDiffOn z hz)
      ((hA p z hz).differentiableWithinAt (by simp))
      ((hB p z hz).differentiableWithinAt (by simp)),hcA p z hz,hcB p z hz,add_zero]

variable [FiniteDimensional ℝ E]

theorem native_family_moser_spacetime_smooth_closed (σ : Form E M 2)
    (hσ : σ.IsSmooth) (hcσ : σ.IsClosed) (a : ℝ→Form E M 1)
    (ha : Form.IsSmoothFamily a univ) :
    (nativeFamilyMoserSpacetime σ a).IsSmooth ∧ (nativeFamilyMoserSpacetime σ a).IsClosed := by
  let Q := nativeFamilyHorizontalLift a
  have hQ : Q.IsSmooth := native_family_horizontal_lift_smooth a ha
  exact actual_sum_spacetime_smooth_closed _ _
    (native_pullback_smooth _ native_family_spacetime_pr_smooth σ hσ)
    (exteriorDerivative_isSmooth Q hQ)
    (native_pullback_closed _ native_family_spacetime_pr_smooth σ hσ hcσ)
    (exteriorDerivative_isClosed Q hQ)

omit [FiniteDimensional ℝ E] in
theorem native_family_moser_spacetime_slice (σ w : Form E M 2) (a : ℝ→Form E M 1)
    (ha : Form.IsSmoothFamily a univ) (t : ℝ)
    (hExact : (w-σ).IsExteriorDerivative (a t)) :
    (Form.pullback (fun p : M=>(p,t)) (nativeFamilyMoserSpacetime σ a) : Form E M 2)=w := by
  let j : M→N := fun p=>(p,t)
  let P : N→M := Prod.fst
  let Q := nativeFamilyHorizontalLift a
  have hj : ContMDiff IE IF ∞ j := native_family_spacetime_slice_smooth t
  have hP : ContMDiff IF IE ∞ P := native_family_spacetime_pr_smooth
  have hQ : Q.IsSmooth := native_family_horizontal_lift_smooth a ha
  have hσ : (Form.pullback j (Form.pullback P σ : Form (E×ℝ) N 2) : Form E M 2)=σ := by
    rw [←actual_native_form_pullback_comp j P hj hP]
    funext p
    change (σ p).compContinuousLinearMap (mfderiv IE IE (id : M→M) p)=σ p
    rw [mfderiv_id]
    ext v
    rfl
  have hd : Form.exteriorDerivative (a t)=w-σ := by
    funext p
    let c := chartAt E p
    have hy := c.map_source (mem_chart_source E p)
    unfold Form.exteriorDerivative
    change (extDerivWithin ((a t).inChart p) c.target (c p)).compContinuousLinearMap
      (mfderiv IE IE c p)=(w-σ) p
    rw [←hExact p (c p) hy,inChart_self_eval]
    have he := mfderiv_extChartAt_self (I:=IE) (x:=p)
    change mfderiv IE IE c p=ContinuousLinearMap.id ℝ E at he
    rw [he]
    ext vs
    rfl
  have hD : (Form.pullback j (Form.exteriorDerivative Q) : Form E M 2)=
      Form.exteriorDerivative (a t) := by
    rw [←actual_native_form_exterior_pullback j hj Q hQ,native_family_horizontal_lift_slice]
  calc
    _=(Form.pullback j (Form.pullback P σ : Form (E×ℝ) N 2) : Form E M 2)+
        (Form.pullback j (Form.exteriorDerivative Q) : Form E M 2) := by
      funext p; ext v; rfl
    _=w := by rw [hσ,hD,hd]; abel

#print axioms native_family_spacetime_inverse_chart_pr_jet
#print axioms native_family_horizontal_lift_chart
#print axioms native_family_horizontal_lift_smooth
#print axioms native_family_horizontal_lift_slice
#print axioms native_family_moser_spacetime_smooth_closed
#print axioms native_family_moser_spacetime_slice
end CannasHarness.Smooth.Ch07ActualFamilySpacetimeForm

