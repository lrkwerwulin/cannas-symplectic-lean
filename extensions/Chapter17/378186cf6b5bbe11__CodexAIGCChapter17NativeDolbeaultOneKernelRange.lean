import CannasHarness.CodexAIGCChapter17NativeDolbeaultOneSquareZero

/-! The original native Dolbeault spans in bidegree (0,1) identify
with the literal kernel and range of the actual smooth Dolbeault maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17NativeDolbeaultKernelRange
open Ch17DolbeaultOneProjection Ch17NativeDolbeaultSquareZero Ch17NativeIntegrableDolbeaultOne
  Ch15GlobalPointwise Ch15ChartNaturality

section Linear
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ}

theorem nativeComplexForm_add_smooth (A B : ComplexForm E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (A+B).IsSmooth := by
  intro p
  change ContDiffOn ℝ ∞ (fun y => ComplexForm.inChart A p y +
    ComplexForm.inChart B p y) (chartAt E p).target
  exact (hA p).add (hB p)

theorem nativeComplexForm_smul_smooth (c : ℂ) (A : ComplexForm E M k)
    (hA : A.IsSmooth) : (c • A).IsSmooth := by
  intro p
  change ContDiffOn ℝ ∞ (fun y => c • ComplexForm.inChart A p y) (chartAt E p).target
  exact (hA p).const_smul c

theorem nativeComplexForm_zero_smooth : (0 : ComplexForm E M k).IsSmooth := by
  intro p
  change ContDiffOn ℝ ∞ (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℂ)) (chartAt E p).target
  exact contDiffOn_const

/-- The actual smooth complex forms on the installed real charted space. -/
def nativeSmoothComplexForms (k : ℕ) : Submodule ℂ (ComplexForm E M k) where
  carrier := {A | A.IsSmooth}
  zero_mem' := nativeComplexForm_zero_smooth
  add_mem' hA hB := nativeComplexForm_add_smooth _ _ hA hB
  smul_mem' c _ hA := nativeComplexForm_smul_smooth c _ hA

/-- The actual real chartwise d is complex-linear in the target coefficient.
The differentiation scalar remains ℝ; multiplication by c commutes with it. -/
theorem nativeComplexExteriorDerivative_smul (c : ℂ) (A : ComplexForm E M k) :
    (c • A).exteriorDerivative = c • A.exteriorDerivative := by
  funext p
  let e := chartAt E p
  let a := ComplexForm.inChart A p
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hu : UniqueDiffWithinAt ℝ e.target (e p) := e.open_target.uniqueDiffWithinAt hy
  change (extDerivWithin (c • a) e.target (e p)).compContinuousLinearMap L =
    c • (extDerivWithin a e.target (e p)).compContinuousLinearMap L
  unfold extDerivWithin
  have hd : fderivWithin ℝ (c • a) e.target (e p) = c • fderivWithin ℝ a e.target (e p) :=
    fderivWithin_const_smul_field (f:=a) c hu
  rw [hd]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    smul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

theorem nativeComplexHasBidegree_zero (J : AlmostComplexStructure E M) (r s : ℕ)
    (h : r+s=k) : (0 : ComplexForm E M k).HasBidegree J r s := by
  refine ⟨h,fun p v => ?_⟩
  change (∑ _ : Fin k, (0 : ℂ)) = Complex.I * ((r : ℂ)-(s : ℂ))*0
  simp

theorem nativeComplexHasBidegree_add (J : AlmostComplexStructure E M) (r s : ℕ)
    (A B : ComplexForm E M k) (hA : A.HasBidegree J r s) (hB : B.HasBidegree J r s) :
    (A+B).HasBidegree J r s := by
  refine ⟨hA.1,fun p v => ?_⟩
  change (∑ j : Fin k, (A p (Function.update v j (J.endomorphism p (v j))) +
    B p (Function.update v j (J.endomorphism p (v j))))) =
    Complex.I * ((r : ℂ)-(s : ℂ)) * (A p v + B p v)
  rw [Finset.sum_add_distrib,hA.2 p v,hB.2 p v]
  ring

theorem nativeComplexHasBidegree_smul (J : AlmostComplexStructure E M) (r s : ℕ)
    (c : ℂ) (A : ComplexForm E M k) (hA : A.HasBidegree J r s) :
    (c • A).HasBidegree J r s := by
  refine ⟨hA.1,fun p v => ?_⟩
  change (∑ j : Fin k, c * A p (Function.update v j (J.endomorphism p (v j)))) =
    Complex.I * ((r : ℂ)-(s : ℂ)) * (c*A p v)
  rw [← Finset.mul_sum,hA.2 p v]
  ring

theorem nativeComplexComponent_add (J : AlmostComplexStructure E M) (i : Fin (k+1))
    (A B C D : ComplexForm E M k) (hC : A.IsComponent J i C) (hD : B.IsComponent J i D) :
    (A+B).IsComponent J i (C+D) := by
  obtain ⟨a,ha,hs,rfl⟩ := hC
  obtain ⟨b,hb,ht,rfl⟩ := hD
  refine ⟨fun j => a j+b j,fun j => nativeComplexHasBidegree_add J _ _ _ _ (ha j) (hb j),?_,rfl⟩
  rw [Finset.sum_add_distrib,hs,ht]

theorem nativeComplexComponent_smul (J : AlmostComplexStructure E M) (i : Fin (k+1))
    (c : ℂ) (A B : ComplexForm E M k) (hB : A.IsComponent J i B) :
    (c • A).IsComponent J i (c • B) := by
  obtain ⟨a,ha,hs,rfl⟩ := hB
  refine ⟨fun j => c • a j,fun j => nativeComplexHasBidegree_smul J _ _ c _ (ha j),?_,rfl⟩
  rw [← Finset.smul_sum,hs]

end Linear

section DegreeZero
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem oneTuple_eq {V : Type*} (v : Fin 1 → V) : ![v 0]=v := by
  funext i
  fin_cases i
  rfl

theorem nativeProjectZeroOne_add (J : AlmostComplexStructure E M)
    (A B : ComplexForm E M 1) :
    projectZeroOne J (A+B) = projectZeroOne J A + projectZeroOne J B := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← oneTuple_eq v]
  change projectZeroOne J (A+B) p ![v 0] =
    projectZeroOne J A p ![v 0] + projectZeroOne J B p ![v 0]
  simp only [projectZeroOne_apply]
  change ((A p ![v 0] + B p ![v 0]) +
    Complex.I * (A p ![J.endomorphism p (v 0)] + B p ![J.endomorphism p (v 0)]))/2 = _
  ring

theorem nativeProjectZeroOne_smul (J : AlmostComplexStructure E M)
    (c : ℂ) (A : ComplexForm E M 1) :
    projectZeroOne J (c • A) = c • projectZeroOne J A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← oneTuple_eq v]
  change projectZeroOne J (c • A) p ![v 0] = c * projectZeroOne J A p ![v 0]
  simp only [projectZeroOne_apply]
  change (c*A p ![v 0] + Complex.I * (c*A p ![J.endomorphism p (v 0)]))/2 = _
  ring

theorem nativeComplexZeroForm_hasBidegree (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 0) : A.HasBidegree J 0 0 := by
  refine ⟨rfl,fun p v => ?_⟩
  rw [Finset.sum_of_isEmpty]
  norm_num

/-- The literal smooth degree-zero Dolbeault operator with actual ∂̄ relation. -/
def nativeDelBarZeroLinear (J : AlmostComplexStructure E M) :
    nativeSmoothComplexForms (E:=E) (M:=M) 0 →ₗ[ℂ] ComplexForm E M 1 where
  toFun f := projectZeroOne J f.val.exteriorDerivative
  map_add' f g := by
    change projectZeroOne J (f.val+g.val).exteriorDerivative = _
    rw [nativeComplexExteriorDerivative_add _ _ f.property g.property,nativeProjectZeroOne_add]
  map_smul' c f := by
    change projectZeroOne J (c • f.val).exteriorDerivative = _
    rw [nativeComplexExteriorDerivative_smul,nativeProjectZeroOne_smul]
    rfl

theorem nativeDelBarZeroLinear_spec (J : AlmostComplexStructure E M)
    (f : nativeSmoothComplexForms (E:=E) (M:=M) 0) :
    IsDelBar (r:=0) (s:=0) J f.val (nativeDelBarZeroLinear J f) :=
  (isDelBar_zero_iff_projectZeroOne J f.val _).mpr rfl

/-- Equality to the previously declared Dolbeault boundary submodule,
not just containment in its generating span. -/
theorem nativeDolbeaultBoundaries_zeroOne_eq_range (J : AlmostComplexStructure E M) :
    dolbeaultBoundaries J 0 1 = LinearMap.range (nativeDelBarZeroLinear J) := by
  change Submodule.span ℂ {A : ComplexForm E M 1 |
    ∃ f : FormsOfBidegree J 0 0, IsDelBar (r:=0) (s:=0) J f.val A} = _
  have h : {A : ComplexForm E M 1 | ∃ f : FormsOfBidegree J 0 0,
      IsDelBar (r:=0) (s:=0) J f.val A} =
    (LinearMap.range (nativeDelBarZeroLinear J) : Set (ComplexForm E M 1)) := by
    ext A
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨⟨f.val,f.property.1⟩,((isDelBar_zero_iff_projectZeroOne J f.val A).mp hf).symm⟩
    · rintro ⟨f,rfl⟩
      exact ⟨⟨f.val,f.property,nativeComplexZeroForm_hasBidegree J f.val⟩,
        nativeDelBarZeroLinear_spec J f⟩
  rw [h,Submodule.span_eq]

end DegreeZero

section DegreeOne
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def nativeSmoothZeroOne (J : AlmostComplexStructure E M) : Submodule ℂ (ComplexForm E M 1) where
  carrier := {A | A.IsSmooth ∧ A.HasBidegree J 0 1}
  zero_mem' := ⟨nativeComplexForm_zero_smooth,nativeComplexHasBidegree_zero J 0 1 rfl⟩
  add_mem' hA hB := ⟨nativeComplexForm_add_smooth _ _ hA.1 hB.1,
    nativeComplexHasBidegree_add J 0 1 _ _ hA.2 hB.2⟩
  smul_mem' c _ hA := ⟨nativeComplexForm_smul_smooth c _ hA.1,
    nativeComplexHasBidegree_smul J 0 1 c _ hA.2⟩

private theorem oneComponent_exists (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : nativeSmoothZeroOne J) :
    ∃ B : ComplexForm E M 2, IsDelBar (r:=0) (s:=1) J A.val B := by
  obtain ⟨B,C,h,hB,hC⟩ := integrable_d_zeroOne_splits J hJ A.val A.property.1 A.property.2
  exact ⟨C,(complexForm_twoComponents J (1 : Fin 3) (0 : Fin 3) (by decide) hB hC h).2.1⟩

private def delBarOneValue (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : nativeSmoothZeroOne J) : ComplexForm E M 2 :=
  Classical.choose (oneComponent_exists J hJ A)

private theorem delBarOneValue_spec (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : nativeSmoothZeroOne J) :
    A.val.exteriorDerivative.IsComponent J (0 : Fin 3) (delBarOneValue J hJ A) :=
  Classical.choose_spec (oneComponent_exists J hJ A)

/-- The literal Dolbeault map on smooth (0,1) forms. Its value is the
existing uniquely characterized component of the actual derivative. -/
def nativeDelBarOneLinear (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable) :
    nativeSmoothZeroOne J →ₗ[ℂ] ComplexForm E M 2 where
  toFun := delBarOneValue J hJ
  map_add' A B := by
    have hu := delBarOneValue_spec J hJ (A+B)
    change (A.val+B.val).exteriorDerivative.IsComponent J (0 : Fin 3)
      (delBarOneValue J hJ (A+B)) at hu
    rw [nativeComplexExteriorDerivative_add _ _ A.property.1 B.property.1] at hu
    exact complexForm_isComponent_unique J hu
      (nativeComplexComponent_add J (0 : Fin 3) _ _ _ _
        (delBarOneValue_spec J hJ A) (delBarOneValue_spec J hJ B))
  map_smul' c A := by
    have hu := delBarOneValue_spec J hJ (c • A)
    change (c • A.val).exteriorDerivative.IsComponent J (0 : Fin 3)
      (delBarOneValue J hJ (c • A)) at hu
    rw [nativeComplexExteriorDerivative_smul] at hu
    exact complexForm_isComponent_unique J hu
      (nativeComplexComponent_smul J (0 : Fin 3) c _ _ (delBarOneValue_spec J hJ A))

theorem nativeDelBarOneLinear_spec (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : nativeSmoothZeroOne J) :
    IsDelBar (r:=0) (s:=1) J A.val (nativeDelBarOneLinear J hJ A) :=
  delBarOneValue_spec J hJ A

/-- View the literal kernel in the ambient complex degree-one fields. -/
def nativeDolbeaultZeroOneKernel (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable) :
    Submodule ℂ (ComplexForm E M 1) :=
  (LinearMap.ker (nativeDelBarOneLinear J hJ)).map (nativeSmoothZeroOne J).subtype

theorem mem_nativeDolbeaultZeroOneKernel (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : ComplexForm E M 1) :
    A ∈ nativeDolbeaultZeroOneKernel J hJ ↔
      A.IsSmooth ∧ A.HasBidegree J 0 1 ∧ IsDelBar (r:=0) (s:=1) J A 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    have he : nativeDelBarOneLinear J hJ a = 0 := LinearMap.mem_ker.mp ha
    exact ⟨a.property.1,a.property.2,he ▸ nativeDelBarOneLinear_spec J hJ a⟩
  · rintro ⟨hA,hT,hD⟩
    let a : nativeSmoothZeroOne J := ⟨A,hA,hT⟩
    refine ⟨a,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact complexForm_isComponent_unique J (nativeDelBarOneLinear_spec J hJ a) hD

/-- The actual kernel equals the original cycle span. -/
theorem nativeDolbeaultCocycles_zeroOne_eq_kernel (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable) :
    dolbeaultCocycles J 0 1 = nativeDolbeaultZeroOneKernel J hJ := by
  unfold dolbeaultCocycles
  have h : {A : ComplexForm E M 1 | A.IsSmooth ∧ A.HasBidegree J 0 1 ∧
    IsDelBar (r:=0) (s:=1) J A 0} = (nativeDolbeaultZeroOneKernel J hJ : Set (ComplexForm E M 1)) := by
    ext A
    exact (mem_nativeDolbeaultZeroOneKernel J hJ A).symm
  rw [h,Submodule.span_eq]

theorem mem_nativeProjectDolbeaultCocycles_zeroOne (J : AlmostComplexStructure E M)
    (hJ : J.IsIntegrable) (A : ComplexForm E M 1) :
    A ∈ dolbeaultCocycles J 0 1 ↔
      A.IsSmooth ∧ A.HasBidegree J 0 1 ∧ IsDelBar (r:=0) (s:=1) J A 0 := by
  rw [nativeDolbeaultCocycles_zeroOne_eq_kernel J hJ]
  exact mem_nativeDolbeaultZeroOneKernel J hJ A

theorem nativeDolbeaultBoundaries_zeroOne_le_cocycles (J : AlmostComplexStructure E M)
    (hJ : J.IsIntegrable) : dolbeaultBoundaries J 0 1 ≤ dolbeaultCocycles J 0 1 := by
  rw [nativeDolbeaultBoundaries_zeroOne_eq_range]
  rintro A ⟨f,rfl⟩
  change projectZeroOne J f.val.exteriorDerivative ∈ dolbeaultCocycles J 0 1
  exact (mem_nativeProjectDolbeaultCocycles_zeroOne J hJ _).mpr
    ⟨nativeProjectZeroOne_smooth J _ (exteriorDerivative_isSmooth _ f.property),
      projectZeroOne_hasBidegree J _,
      nativeDelBar_squared_zeroForm J hJ f.val f.property _ (nativeDelBarZeroLinear_spec J f)⟩

end DegreeOne
end CannasHarness.Smooth.Ch17NativeDolbeaultKernelRange
