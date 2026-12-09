import CannasHarness.CodexAIGCChapter17NativeIntegrableDolbeaultOneType
import CannasHarness.CodexAIGCChapter17NativeDolbeaultScalarCorrection

/-! The actual degree-zero Dolbeault derivative squares to zero on an
arbitrary integrable real model. Therefore the verified scalar correction
really preserves smooth (0,1) cocycles. No quotient comparison yet. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17NativeDolbeaultSquareZero
open Ch17DolbeaultOneProjection Ch17DolbeaultCoefficients Ch17NativeIntegrableDolbeaultOne
  Ch17KahlerSurfaceAlgebra Ch17TopFormLinearity Ch15ChartNaturality Ch30CartanPrincipal
  Ch17HodgeCovector

section Differential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ}

theorem nativeComplexForm_sub_smooth (A B : ComplexForm E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (A-B).IsSmooth := by
  intro p
  change ContDiffOn ℝ ∞ (fun y => ComplexForm.inChart A p y -
    ComplexForm.inChart B p y) (chartAt E p).target
  exact (hA p).sub (hB p)

theorem nativeComplexExteriorDerivative_add (A B : ComplexForm E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).exteriorDerivative = A.exteriorDerivative + B.exteriorDerivative := by
  funext p
  let e := chartAt E p
  let A' := ComplexForm.inChart A p
  let B' := ComplexForm.inChart B p
  let L := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hs : UniqueDiffWithinAt ℝ e.target (e p) := e.open_target.uniqueDiffWithinAt hy
  have ha : DifferentiableWithinAt ℝ A' e.target (e p) :=
    (hA p).differentiableOn (by simp) _ hy
  have hb : DifferentiableWithinAt ℝ B' e.target (e p) :=
    (hB p).differentiableOn (by simp) _ hy
  change (extDerivWithin (A'+B') e.target (e p)).compContinuousLinearMap L =
    (extDerivWithin A' e.target (e p)).compContinuousLinearMap L +
      (extDerivWithin B' e.target (e p)).compContinuousLinearMap L
  rw [extDerivWithin_add hs ha hb]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem nativeComplexExteriorDerivative_sub (A B : ComplexForm E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A-B).exteriorDerivative = A.exteriorDerivative - B.exteriorDerivative := by
  have hc := nativeComplexForm_sub_smooth A B hA hB
  have he : (A-B+B : ComplexForm E M k) = A := sub_add_cancel A B
  have hd := nativeComplexExteriorDerivative_add (A-B) B hc hB
  rw [he] at hd
  exact eq_sub_iff_add_eq.mpr hd.symm

theorem nativeComplexExteriorDerivative_squared [FiniteDimensional ℝ E]
    (A : ComplexForm E M k) (hA : A.IsSmooth) :
    A.exteriorDerivative.exteriorDerivative = 0 := by
  let B := A.exteriorDerivative
  have hB := exteriorDerivative_isSmooth A hA
  have re : complexFormReal B.exteriorDerivative = 0 := calc
    _ = (complexFormReal B).exteriorDerivative :=
      complexFormCoordinate_exteriorDerivative Complex.reCLM B hB
    _ = (complexFormReal A).exteriorDerivative.exteriorDerivative :=
      congrArg Form.exteriorDerivative (complexFormCoordinate_exteriorDerivative Complex.reCLM A hA)
    _ = 0 := nativeExteriorDerivative_squared _ (complexFormCoordinate_smooth _ _ hA)
  have im : complexFormImag B.exteriorDerivative = 0 := calc
    _ = (complexFormImag B).exteriorDerivative :=
      complexFormCoordinate_exteriorDerivative Complex.imCLM B hB
    _ = (complexFormImag A).exteriorDerivative.exteriorDerivative :=
      congrArg Form.exteriorDerivative (complexFormCoordinate_exteriorDerivative Complex.imCLM A hA)
    _ = 0 := nativeExteriorDerivative_squared _ (complexFormCoordinate_smooth _ _ hA)
  change B.exteriorDerivative = 0
  rw [← complexFormOfRealPair_real_imag B.exteriorDerivative,re,im]
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0
  simp

/-- Smoothness of the literal negative-i projection on any real model,
without the compact-four-dimensional assumptions of the Poisson theorem. -/
theorem nativeProjectZeroOne_smooth (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) : (projectZeroOne J A).IsSmooth := by
  let R : SmoothForms (E:=E) (M:=M) 1 :=
    ⟨complexFormReal A,complexFormCoordinate_smooth _ _ hA⟩
  let I₁ : SmoothForms (E:=E) (M:=M) 1 :=
    ⟨complexFormImag A,complexFormCoordinate_smooth _ _ hA⟩
  let X : SmoothForms (E:=E) (M:=M) 1 :=
    ⟨pullOneManifold J R.val,pullOneManifold_isSmooth J R.val R.property⟩
  let Y : SmoothForms (E:=E) (M:=M) 1 :=
    ⟨pullOneManifold J I₁.val,pullOneManifold_isSmooth J I₁.val I₁.property⟩
  let Br := (2 : ℝ)⁻¹ • (R-Y)
  let Bi := (2 : ℝ)⁻¹ • (I₁+X)
  have hr : complexFormReal (projectZeroOne J A) = Br.val := complexFormReal_projectZeroOne J A
  have hi : complexFormImag (projectZeroOne J A) = Bi.val := complexFormImag_projectZeroOne J A
  rw [← complexFormOfRealPair_real_imag (projectZeroOne J A),hr,hi]
  exact complexFormOfRealPair_smooth _ _ Br.property Bi.property

theorem nativeProjectOneZero_smooth (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) : (projectOneZero J A).IsSmooth := by
  have he : projectOneZero J A = A - projectZeroOne J A :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (projectZeroOne_add_projectOneZero J A))
  rw [he]
  exact nativeComplexForm_sub_smooth _ _ hA (nativeProjectZeroOne_smooth J A hA)

end Differential

section Components
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ}

theorem nativeComplexHasBidegree_sub (J : AlmostComplexStructure E M) (r s : ℕ)
    (A B : ComplexForm E M k) (hA : A.HasBidegree J r s) (hB : B.HasBidegree J r s) :
    (A-B).HasBidegree J r s := by
  refine ⟨hA.1,fun p v => ?_⟩
  have ha := hA.2 p v
  have hb := hB.2 p v
  change (∑ j : Fin k, (A p (Function.update v j (J.endomorphism p (v j))) -
    B p (Function.update v j (J.endomorphism p (v j))))) =
      Complex.I * ((r : ℂ)-(s : ℂ)) * (A p v - B p v)
  rw [Finset.sum_sub_distrib,ha,hb]
  ring

theorem nativeComplexComponent_zero (J : AlmostComplexStructure E M) (i : Fin (k+1)) :
    (0 : ComplexForm E M k).IsComponent J i 0 := by
  refine ⟨fun _ => 0,fun j => ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt),?_⟩,by simp,rfl⟩
  intro p v
  change (∑ _ : Fin k, (0 : ℂ)) = _
  simp

theorem nativeComplexComponent_sub (J : AlmostComplexStructure E M) (i : Fin (k+1))
    (A B C D : ComplexForm E M k)
    (hC : A.IsComponent J i C) (hD : B.IsComponent J i D) :
    (A-B).IsComponent J i (C-D) := by
  obtain ⟨a,ha,has,rfl⟩ := hC
  obtain ⟨b,hb,hbs,rfl⟩ := hD
  refine ⟨fun j => a j - b j,fun j => nativeComplexHasBidegree_sub J _ _ _ _ (ha j) (hb j),?_,rfl⟩
  rw [Finset.sum_sub_distrib,has,hbs]

end Components

section One
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual square-zero for the existing degree-zero and degree-one
Dolbeault relations, with no square-zero premise. -/
theorem nativeDelBar_squared_zeroForm (J : AlmostComplexStructure E M)
    (hJ : J.IsIntegrable) (f : ComplexForm E M 0) (hf : f.IsSmooth)
    (B : ComplexForm E M 1) (hB : IsDelBar (r:=0) (s:=0) J f B) :
    IsDelBar (r:=0) (s:=1) J B 0 := by
  rw [(isDelBar_zero_iff_projectZeroOne J f B).mp hB]
  let df := f.exteriorDerivative
  let F := projectZeroOne J df
  let G := projectOneZero J df
  have hdf : df.IsSmooth := exteriorDerivative_isSmooth f hf
  have hF : F.IsSmooth := nativeProjectZeroOne_smooth J df hdf
  have hG : G.IsSmooth := nativeProjectOneZero_smooth J df hdf
  have hT : F+G=df := projectZeroOne_add_projectOneZero J df
  have hd : F.exteriorDerivative + G.exteriorDerivative = 0 :=
    (nativeComplexExteriorDerivative_add F G hF hG).symm.trans
      ((congrArg ComplexForm.exteriorDerivative hT).trans (nativeComplexExteriorDerivative_squared f hf))
  have hF' : F.exteriorDerivative = (0 : ComplexForm E M 2) - G.exteriorDerivative :=
    eq_sub_iff_add_eq.mpr hd
  have hG' : G.exteriorDerivative.IsComponent J (0 : Fin 3) 0 :=
    nativeNoZeroTwoComponentOnOneZero_of_integrable J hJ G hG (projectOneZero_hasBidegree J df)
  change F.exteriorDerivative.IsComponent J (0 : Fin 3) 0
  rw [hF']
  simpa only [sub_self] using nativeComplexComponent_sub J (0 : Fin 3) _ _ 0 0
    (nativeComplexComponent_zero J (0 : Fin 3)) hG'

/-- Subtracting a smooth literal degree-zero Dolbeault boundary from a
smooth (0,1) cocycle preserves its smoothness, type and actual closedness. -/
theorem nativeDelBar_closedZeroOne_sub_boundary (J : AlmostComplexStructure E M)
    (hJ : J.IsIntegrable) (A : ComplexForm E M 1) (hA : A.IsSmooth)
    (hType : A.HasBidegree J 0 1) (hClosed : IsDelBar (r:=0) (s:=1) J A 0)
    (f : ComplexForm E M 0) (hf : f.IsSmooth)
    (B : ComplexForm E M 1) (hB : IsDelBar (r:=0) (s:=0) J f B) :
    (A-B).IsSmooth ∧ (A-B).HasBidegree J 0 1 ∧ IsDelBar (r:=0) (s:=1) J (A-B) 0 := by
  have hp := (isDelBar_zero_iff_projectZeroOne J f B).mp hB
  have hBS : B.IsSmooth := hp.symm ▸ nativeProjectZeroOne_smooth J _ (exteriorDerivative_isSmooth f hf)
  have hBT : B.HasBidegree J 0 1 := hp.symm ▸ projectZeroOne_hasBidegree J f.exteriorDerivative
  refine ⟨nativeComplexForm_sub_smooth A B hA hBS,
    nativeComplexHasBidegree_sub J _ _ _ _ hType hBT,?_⟩
  have hClosedB := nativeDelBar_squared_zeroForm J hJ f hf B hB
  change (A-B).exteriorDerivative.IsComponent J (0 : Fin 3) 0
  rw [nativeComplexExteriorDerivative_sub A B hA hBS]
  simpa only [sub_self] using nativeComplexComponent_sub J (0 : Fin 3) _ _ 0 0 hClosed hClosedB

end One

section AppliedCorrection
open Ch17EuclideanStokes Ch17HodgeOverlap Ch17DolbeaultScalarCorrection

local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
  [IsManifold 𝓘(ℝ,V₄) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- In the same positive-atlas compact connected four-dimensional
model, the actual Poisson correction produces a smooth, pure, literal
Dolbeault cocycle with both real codifferentials zero. -/
theorem nativeDolbeaultClosedZeroOne_coclosed_representative
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable)
    (hg : IsCompatibleTriple w g J) (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (ha : PositiveAtlas b₄ M)
    (A : ComplexForm V₄ M 1) (hA : A.IsSmooth)
    (hType : A.HasBidegree J 0 1) (hClosed : IsDelBar (r:=0) (s:=1) J A 0) :
    ∃ (f : ComplexForm V₄ M 0) (B : ComplexForm V₄ M 1),
      f.IsSmooth ∧ B.IsSmooth ∧ IsDelBar (r:=0) (s:=0) J f B ∧
      (A-B).IsSmooth ∧ (A-B).HasBidegree J 0 1 ∧ IsDelBar (r:=0) (s:=1) J (A-B) 0 ∧
      manifoldMetricCodifferential b₄ (by decide : 1≤4) g.metric (complexFormReal (A-B)) = 0 ∧
      manifoldMetricCodifferential b₄ (by decide : 1≤4) g.metric (complexFormImag (A-B)) = 0 := by
  obtain ⟨f,B,hf,hBS,hB,hδr,hδi⟩ := nativeDolbeaultOne_coclosed_correction w g J hg ho ha A hA
  obtain ⟨hS,hT,hC⟩ := nativeDelBar_closedZeroOne_sub_boundary J hJ A hA hType hClosed f hf B hB
  exact ⟨f,B,hf,hBS,hB,hS,hT,hC,hδr,hδi⟩

end AppliedCorrection

end CannasHarness.Smooth.Ch17NativeDolbeaultSquareZero
