import CannasHarness.CodexAIGCChapter17NativeCircleProductOpen
import CannasHarness.CodexAIGCChapter17NativeTwoOpenExact

/-! Genuine smooth exactness of every closed two-form on the native
circle–three-sphere product, via the two actual antipodal circle charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Module IsManifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch17Sphere
open Ch06Homotopy Ch30NativeMoser Ch30CartanPrincipal Ch17NativeTwoOpen

section Transfer
variable {F E M N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- Pullback along the genuine smooth inverse principle, in literal
native exterior calculus. -/
theorem closed_primitive_of_diffeo {k : ℕ}
    (d : M ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,E)⟯ N)
    (he : ∀ A : Form E N (k+1), A.IsSmooth → A.IsClosed →
      ∃ B : Form E N k, B.IsSmooth ∧ B.exteriorDerivative = A)
    (A : Form F M (k+1)) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form F M k, B.IsSmooth ∧ B.exteriorDerivative = A := by
  let f : M → N := d
  let g : N → M := d.symm
  have hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := d.contMDiff_toFun
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g := d.contMDiff_invFun
  let W := Form.pullback (E := E) g A
  obtain ⟨B,hB,hbd⟩ := he W (nativePullback_isSmooth A hA hg)
    (nativeCollarForm_pullback_isClosed A hA hc g hg)
  refine ⟨Form.pullback (E := F) f B,nativePullback_isSmooth B hB hf,?_⟩
  rw [nativeExteriorDerivative_pullback B hB hf,hbd,show W = Form.pullback g A from rfl,
    ← tubularPullback_comp g f hg hf,show g ∘ f = id from funext d.left_inv,tubularPullback_id]

theorem closed_one_scalar_of_diffeo
    (d : M ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,E)⟯ N)
    (he : ∀ A : Form E N 1, A.IsSmooth → A.IsClosed →
      ∃ B : N → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ B ∧ scalarDifferentialForm (E := E) B = A)
    (A : Form F M 1) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : M → ℝ, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ B ∧ scalarDifferentialForm (E := F) B = A := by
  let f : M → N := d
  let g : N → M := d.symm
  have hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := d.contMDiff_toFun
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g := d.contMDiff_invFun
  let W := Form.pullback (E := E) g A
  obtain ⟨B,hB,hbd⟩ := he W (nativePullback_isSmooth A hA hg)
    (nativeCollarForm_pullback_isClosed A hA hc g hg)
  refine ⟨B ∘ f,hB.comp hf,?_⟩
  rw [← scalar_d_pullback hf hB,hbd,show W = Form.pullback g A from rfl,
    ← tubularPullback_comp g f hg hf,show g ∘ f = id from funext d.left_inv,tubularPullback_id]

end Transfer

section Product

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [Fact (finrank ℝ G = 3+1)]

local notation "I1" => 𝓘(ℝ,V 1)
local notation "I3" => 𝓘(ℝ,V 3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "PF" => V 3 × V 1
local notation "EF" => V 1 × V 3
local notation "IP" => 𝓘(ℝ,PF)
local notation "IQ" => 𝓘(ℝ,EF)
local notation "IC" => 𝓘(ℝ,V 3 × ℝ)

local instance exactnessSphereCircleChart : ChartedSpace PF (sphereCircleProduct G) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 3) (V 1)) (sphereCircleProduct G))
local instance exactnessSphereCircleManifold : IsManifold IP ∞ (sphereCircleProduct G) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := I3) (I' := I1) (S G) Circle

local instance exactnessSphereLineChart : ChartedSpace (V 3 × ℝ) (S G × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 3) ℝ) (S G × ℝ))
local instance exactnessSphereLineManifold : IsManifold IC ∞ (S G × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := I3) (I' := IR) (S G) ℝ

local instance exactnessSpherePunctureChart : ChartedSpace (V 3 × ℝ) (S G × puncture ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 3) ℝ) (S G × puncture ℝ))
local instance exactnessSpherePunctureManifold : IsManifold IC ∞ (S G × puncture ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := I3) (I' := IR) (S G) (puncture ℝ)

theorem circleProductOpen_closed_two_has_primitive (a : S G) (p : Circle)
    (A : Form PF (circleProductOpen G (circlePoleOpen p)) 2)
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form PF (circleProductOpen G (circlePoleOpen p)) 1,
      B.IsSmooth ∧ B.exteriorDerivative = A :=
  closed_primitive_of_diffeo (circlePoleProductDiffeo p)
    (sphereThreeCylinder_closed_two_has_primitive a) A hA hc

theorem circleProductOverlap_closed_one_exact (a : S G) (p : Circle)
    (A : Form PF (circleProductOpen G (circleBothOpen p)) 1)
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ f : circleProductOpen G (circleBothOpen p) → ℝ, ContMDiff IP IR ∞ f ∧
      scalarDifferentialForm (E := PF) f = A := by
  exact closed_one_scalar_of_diffeo (circleOverlapProductDiffeo p)
    (puncturedLineCylinder_closed_one_exact
      (sphere_closed_one_has_smooth_primitive (n := 3) (by decide) a)) A hA hc

private def circleHeight (a x : Circle) : ℝ := inner ℝ (a : ℂ) (x : ℂ)

private theorem circleHeight_smooth (a : Circle) : ContMDiff I1 IR ∞ (circleHeight a) := by
  letI : Fact (finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
  exact (innerSL ℝ (a : ℂ)).contDiff.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))

private theorem circleHeight_self (a : Circle) : circleHeight a a = 1 := by
  rw [circleHeight,real_inner_self_eq_norm_sq,Circle.norm_coe a]
  norm_num

private theorem circleHeight_neg (a : Circle) : circleHeight a (-a) = -1 := by
  change inner ℝ (a : ℂ) (-(a : ℂ)) = -1
  rw [inner_neg_right]
  exact congrArg Neg.neg (circleHeight_self a)

private def circleHeightCut (a z : Circle) : ℝ := Real.smoothTransition (circleHeight a z+1/2)

private theorem circleHeightCut_smooth (a : Circle) : ContMDiff I1 IR ∞ (circleHeightCut a) := by
  have h : ContDiff ℝ ∞ (fun r : ℝ ↦ Real.smoothTransition (r+1/2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact h.contMDiff.comp (circleHeight_smooth a)

omit [Fact (finrank ℝ G = 3+1)] [InnerProductSpace ℝ G] in
private theorem circle_product_open_inter (p : Circle) :
    openIntersection (circleProductOpen G (circlePoleOpen p))
      (circleProductOpen G (circlePoleOpen (-p))) =
        circleProductOpen G (circleBothOpen p) := by
  ext q
  change (q.2 ∈ circlePoleOpen p ∧ q.2 ∈ circlePoleOpen (-p)) ↔
    (q.2 ≠ p ∧ q.2 ≠ -p)
  rw [mem_circlePoleOpen,mem_circlePoleOpen]

/-- All hypotheses of the genuine native two-open form gluing are discharged
by the actual full real cylinder charts and the two-sign overlap. -/
theorem sphereCircle_closed_two_has_primitive (a : S G) (p : Circle)
    (A : Form PF (sphereCircleProduct G) 2) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form PF (sphereCircleProduct G) 1, B.IsSmooth ∧ B.exteriorDerivative = A := by
  let U := circleProductOpen G (circlePoleOpen p)
  let W := circleProductOpen G (circlePoleOpen (-p))
  let O := openIntersection U W
  let h : sphereCircleProduct G → ℝ := fun z ↦ circleHeight p z.2
  let c : sphereCircleProduct G → ℝ := fun z ↦ circleHeightCut p z.2
  have hPr : ContMDiff IP I1 ∞ (Prod.snd : sphereCircleProduct G → Circle) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hC := (circleHeightCut_smooth p).comp hPr
  have hcov (q : sphereCircleProduct G) : q ∈ U ∨ q ∈ W := circle_poleOpens_cover p q.2
  have h₁ : ∀ A : Form PF O 1, A.IsSmooth → A.IsClosed →
      ∃ f : O → ℝ, ContMDiff IP IR ∞ f ∧ scalarDifferentialForm (E := PF) f = A := by
    rw [show O = circleProductOpen G (circleBothOpen p) from circle_product_open_inter p]
    exact circleProductOverlap_closed_one_exact a p
  refine native_closed_two_of_two_opens U W hcov
    (circleProductOpen_closed_two_has_primitive a p)
    (circleProductOpen_closed_two_has_primitive a (-p))
    h₁ c hC ?_ ?_ A hA hc
  · intro z hz
    have hnot : z.1.2 ∉ circlePoleOpen (-p) := fun hv ↦ hz ⟨z.2,hv⟩
    have hPole : z.1.2 = -p := by by_contra H; exact hnot ((mem_circlePoleOpen _ _).mpr H)
    have hC₀ : Continuous (fun q : U ↦ h q) :=
      ((circleHeight_smooth p).comp hPr).continuous.comp continuous_subtype_val
    have he : ∀ᶠ q : U in 𝓝 z, h q < -(1/2 : ℝ) :=
      hC₀.continuousAt.eventually (gt_mem_nhds (by
        change circleHeight p z.1.2 < -(1/2 : ℝ)
        rw [hPole,circleHeight_neg]
        norm_num))
    filter_upwards [he] with q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro z hz
    have hnot : z.1.2 ∉ circlePoleOpen p := fun hv ↦ hz ⟨hv,z.2⟩
    have hPole : z.1.2 = p := by by_contra H; exact hnot ((mem_circlePoleOpen _ _).mpr H)
    have hC₀ : Continuous (fun q : W ↦ h q) :=
      ((circleHeight_smooth p).comp hPr).continuous.comp continuous_subtype_val
    have he : ∀ᶠ q : W in 𝓝 z, (1/2 : ℝ) < h q :=
      hC₀.continuousAt.eventually (lt_mem_nhds (by
        change (1/2 : ℝ) < circleHeight p z.1.2
        rw [hPole,circleHeight_self]
        norm_num))
    filter_upwards [he] with q hq
    change 1-Real.smoothTransition (h q+1/2) = 0
    rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

local instance exactnessCircleSphereChart : ChartedSpace EF (Circle × S G) :=
  inferInstanceAs (ChartedSpace (ModelProd (V 1) (V 3)) (Circle × S G))
local instance exactnessCircleSphereManifold : IsManifold IQ ∞ (Circle × S G) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := I1) (I' := I3) Circle (S G)

/-- Exactness on the literal ordered standard product S¹×S³. -/
theorem circleSphere_closed_two_has_primitive (a : S G)
    (A : Form EF (Circle × S G) 2) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form EF (Circle × S G) 1, B.IsSmooth ∧ B.exteriorDerivative = A := by
  let d : (Circle × S G) ≃ₘ⟮IQ,IP⟯ sphereCircleProduct G := by
    rw [modelWithCornersSelf_prod (E := V 1) (F := V 3),
      modelWithCornersSelf_prod (E := V 3) (F := V 1)]
    exact Diffeomorph.prodComm I1 I3 Circle (S G) ∞
  exact closed_primitive_of_diffeo d (sphereCircle_closed_two_has_primitive a 1) A hA hc

theorem circleSphere_deRhamTwo_cocycles_le_boundaries (a : S G) :
    deRhamCocycles EF (Circle × S G) univ 2 ≤ deRhamBoundaries EF (Circle × S G) univ 2 := by
  apply Submodule.span_le.mpr
  intro A hA
  have h1 : A.IsSmooth := by
    intro p
    simpa only [preimage_univ,inter_univ] using hA.1 p
  have hd : A.exteriorDerivative = 0 := funext (fun p ↦ hA.2 p (mem_univ p))
  obtain ⟨B,hB,hBd⟩ := circleSphere_closed_two_has_primitive a A h1
    (nativeForm_closed_of_exteriorDerivative_zero A h1 hd)
  apply Submodule.subset_span
  refine ⟨B,?_,fun p _ ↦ (congrFun hBd p).symm⟩
  intro p
  simpa only [preimage_univ,inter_univ] using hB p

theorem circleSphere_realDeRhamTwo_subsingleton (a : S G) :
    Subsingleton (DeRhamCohomology EF (Circle × S G) univ 2) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply eq_top_iff.mpr
  intro v _
  exact circleSphere_deRhamTwo_cocycles_le_boundaries a v.2

end Product

set_option backward.isDefEq.respectTransparency false in
theorem standardCircleSphere_realDeRhamTwo_zero :
    letI : Fact (finrank ℝ (V 4) = 3+1) := ⟨finrank_euclideanSpace_fin⟩
    letI : ChartedSpace (V 1 × V 3) (Circle × S (V 4)) :=
      inferInstanceAs (ChartedSpace (ModelProd (V 1) (V 3)) (Circle × S (V 4)))
    Subsingleton (DeRhamCohomology (V 1 × V 3) (Circle × S (V 4)) univ 2) := by
  letI : Fact (finrank ℝ (V 4) = 3+1) := ⟨finrank_euclideanSpace_fin⟩
  exact circleSphere_realDeRhamTwo_subsingleton (standardPole 3)

end CannasHarness.Smooth.Ch17Sphere
