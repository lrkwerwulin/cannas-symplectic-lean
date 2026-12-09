import CannasHarness.CodexAIGCChapter17NativeDolbeaultComplexCoefficients
import CannasHarness.CodexAIGCChapter17NativeHistoricalScalarOperatorBridge
import CannasHarness.CodexAIGCChapter17NativeKahlerHarmonicOne

/-! On the actual native four-dimensional model, the two real components of
δ∂̄f are those of the scalar Hodge Laplacian divided by two. The checked
real scalar Poisson theorem therefore supplies a genuine Dolbeault-boundary
correction killing both codifferentials. No arbitrary-atlas derivative
splitting, Dolbeault square-zero or quotient equivalence is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17DolbeaultScalarCorrection
open Ch17DolbeaultOneProjection Ch17DolbeaultCoefficients
  Ch17EuclideanStokes Ch17TopFormLinearity Ch17ScalarHodge Ch17HodgeOverlap
  Ch17NativeScalarPoissonEnergy Ch17NativeHistoricalScalarOperatorBridge
  Ch17ManifoldHodgeLaplacian Ch17KahlerSurfaceAlgebra Ch15ChartNaturality Ch30CartanPrincipal
  Ch17NativeCompactStokes

local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
  [IsManifold 𝓘(ℝ,V₄) ∞ M] [T2Space M] [CompactSpace M]
local notation "Z" => SmoothForms (E:=V₄) (M:=M) 0
local notation "O" => SmoothForms (E:=V₄) (M:=M) 1
local notation "δ₁" => manifoldMetricCodifferential b₄ (by decide : 1≤4)
local notation "Δ₀" => fun g A => manifoldHodgeLaplacian b₄ g 0 (Nat.zero_le 4) A

private def G₀ (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ha : PositiveAtlas b₄ M) : NativeScalarEnergyData M :=
  ⟨g.metric,ha,kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg⟩

private abbrev δS (G : NativeScalarEnergyData M) : O →ₗ[ℝ] Z :=
  degreeOneDelta G.metric G.positiveAtlas G.metricSmooth

private def R (J : AlmostComplexStructure V₄ M) (A : O) : O :=
  ⟨pullOneManifold J A.val,pullOneManifold_isSmooth J A.val A.property⟩

private theorem realDelta_rotated_scalarDiff_zero
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (ha : PositiveAtlas b₄ M) (f : Z) :
    δS (G₀ w g J hg ha) (R J (scalarD f)) = 0 := by
  apply Subtype.ext
  change δ₁ g.metric (pullOneManifold J f.val.exteriorDerivative) = 0
  exact kahler_Jstar_coclosed_of_closed b₄ w g J hg ho _ (scalarD f).property
    (nativeExteriorDerivative_squared f.val f.property)

/-- Literal smoothness of the degree-one projected component, derived
from its real and imaginary coefficients and the actual smooth J* action. -/
theorem projectZeroOne_isSmooth (J : AlmostComplexStructure V₄ M)
    (A : ComplexForm V₄ M 1) (hA : A.IsSmooth) :
    (projectZeroOne J A).IsSmooth := by
  let Aᵣ : O := ⟨complexFormReal A,complexFormCoordinate_smooth _ A hA⟩
  let Aᵢ : O := ⟨complexFormImag A,complexFormCoordinate_smooth _ A hA⟩
  let Bᵣ : O := (2 : ℝ)⁻¹ • (Aᵣ - R J Aᵢ)
  let Bᵢ : O := (2 : ℝ)⁻¹ • (Aᵢ + R J Aᵣ)
  have hr : complexFormReal (projectZeroOne J A) = Bᵣ.val :=
    complexFormReal_projectZeroOne J A
  have hi : complexFormImag (projectZeroOne J A) = Bᵢ.val :=
    complexFormImag_projectZeroOne J A
  rw [← complexFormOfRealPair_real_imag (projectZeroOne J A),hr,hi]
  exact complexFormOfRealPair_smooth _ _ Bᵣ.property Bᵢ.property

/-- The actual two real parts of δ∂̄f equal half the respective scalar
Hodge Laplacians; the two rotated exact differentials have zero δ. -/
theorem nativeDelta_projectZeroOne_d (w : SymplecticForm V₄ M)
    (g : SmoothRiemannianMetric V₄ M) (J : AlmostComplexStructure V₄ M)
    (hg : IsCompatibleTriple w g J) (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (ha : PositiveAtlas b₄ M)
    (f : ComplexForm V₄ M 0) (hf : f.IsSmooth) :
    δ₁ g.metric (complexFormReal (projectZeroOne J f.exteriorDerivative)) =
        (2 : ℝ)⁻¹ • Δ₀ g.metric (complexFormReal f) ∧
      δ₁ g.metric (complexFormImag (projectZeroOne J f.exteriorDerivative)) =
        (2 : ℝ)⁻¹ • Δ₀ g.metric (complexFormImag f) := by
  let G := G₀ w g J hg ha
  let fᵣ : Z := ⟨complexFormReal f,complexFormCoordinate_smooth _ f hf⟩
  let fᵢ : Z := ⟨complexFormImag f,complexFormCoordinate_smooth _ f hf⟩
  have hdr : complexFormReal f.exteriorDerivative = (scalarD fᵣ).val :=
    complexFormCoordinate_exteriorDerivative _ f hf
  have hdi : complexFormImag f.exteriorDerivative = (scalarD fᵢ).val :=
    complexFormCoordinate_exteriorDerivative _ f hf
  have hzr := realDelta_rotated_scalarDiff_zero w g J hg ho ha fᵣ
  have hzi := realDelta_rotated_scalarDiff_zero w g J hg ho ha fᵢ
  have hr : complexFormReal (projectZeroOne J f.exteriorDerivative) =
      (((2 : ℝ)⁻¹ • (scalarD fᵣ - R J (scalarD fᵢ))) : O).val := by
    rw [complexFormReal_projectZeroOne,hdr,hdi]
    rfl
  have hi : complexFormImag (projectZeroOne J f.exteriorDerivative) =
      (((2 : ℝ)⁻¹ • (scalarD fᵢ + R J (scalarD fᵣ))) : O).val := by
    rw [complexFormImag_projectZeroOne,hdr,hdi]
    rfl
  have hmapr : δS G (scalarD fᵣ - R J (scalarD fᵢ)) = δS G (scalarD fᵣ) :=
    (map_sub (δS G) (scalarD fᵣ) (R J (scalarD fᵢ))).trans
      (by
        rw [show δS G (R J (scalarD fᵢ)) = 0 from hzi]
        exact sub_zero (δS G (scalarD fᵣ)))
  have hmapi : δS G (scalarD fᵢ + R J (scalarD fᵣ)) = δS G (scalarD fᵢ) :=
    (map_add (δS G) (scalarD fᵢ) (R J (scalarD fᵣ))).trans
      (by
        rw [show δS G (R J (scalarD fᵣ)) = 0 from hzr]
        exact add_zero (δS G (scalarD fᵢ)))
  constructor
  · rw [hr]
    have h := (map_smul (δS G) ((2 : ℝ)⁻¹) (scalarD fᵣ - R J (scalarD fᵢ))).trans
      (congrArg (fun F : Z => (2 : ℝ)⁻¹ • F) hmapr)
    exact (congrArg (fun F : Z => F.val) h).trans
      (congrArg (fun F : Form V₄ M 0 => (2 : ℝ)⁻¹ • F)
        (historicalScalarDeltaD_eq_nativeLaplacian G fᵣ))
  · rw [hi]
    have h := (map_smul (δS G) ((2 : ℝ)⁻¹) (scalarD fᵢ + R J (scalarD fᵣ))).trans
      (congrArg (fun F : Z => (2 : ℝ)⁻¹ • F) hmapi)
    exact (congrArg (fun F : Z => F.val) h).trans
      (congrArg (fun F : Form V₄ M 0 => (2 : ℝ)⁻¹ • F)
        (historicalScalarDeltaD_eq_nativeLaplacian G fᵢ))

private theorem deltaCoordinate_sub (G : NativeScalarEnergyData M) (A B : O) :
    δ₁ G.metric (A.val - B.val) = δ₁ G.metric A.val - δ₁ G.metric B.val := by
  exact congrArg (fun f : Z => f.val) (map_sub (δS G) A B)

/-- A smooth degree-zero Dolbeault boundary whose two real
codifferentials vanish is zero. The native compact real adjoint applied
to each scalar derivative gives this uniqueness without a separate
complex Hermitian integration construction. -/
theorem nativeDolbeaultOne_coclosed_boundary_eq_zero
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (ha : PositiveAtlas b₄ M)
    (f : ComplexForm V₄ M 0) (hf : f.IsSmooth) (B : ComplexForm V₄ M 1)
    (hB : IsDelBar (r:=0) (s:=0) J f B)
    (hR : δ₁ g.metric (complexFormReal B) = 0)
    (hI : δ₁ g.metric (complexFormImag B) = 0) : B = 0 := by
  have hp := (isDelBar_zero_iff_projectZeroOne J f B).mp hB
  obtain ⟨hr,hi⟩ := nativeDelta_projectZeroOne_d w g J hg ho ha f hf
  rw [hp,hr] at hR
  rw [hp,hi] at hI
  have removeHalf (A : Form V₄ M 0) (hA : (2 : ℝ)⁻¹ • A = 0) : A = 0 := by
    have he := congrArg (fun a : Form V₄ M 0 => (2 : ℝ) • a) hA
    simpa only [smul_smul,mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul,
      smul_zero] using he
  let R₀ := complexFormReal f
  let I₀ := complexFormImag f
  have hRs : R₀.IsSmooth := complexFormCoordinate_smooth _ _ hf
  have hIs : I₀.IsSmooth := complexFormCoordinate_smooth _ _ hf
  have hDR : δ₁ g.metric R₀.exteriorDerivative = 0 :=
    (manifoldLaplacian_zero_eq b₄ g.metric (by decide : 1≤4) R₀).symm.trans (removeHalf _ hR)
  have hDI : δ₁ g.metric I₀.exteriorDerivative = 0 :=
    (manifoldLaplacian_zero_eq b₄ g.metric (by decide : 1≤4) I₀).symm.trans (removeHalf _ hI)
  have hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  have heR : R₀.exteriorDerivative = 0 :=
    nativeCompact_exact_coclosed_eq_zero (k:=0) (l:=3) b₄ ha rfl g.metric hm
      _ R₀ (realExteriorDerivative_isSmooth _ hRs) hRs rfl hDR
  have heI : I₀.exteriorDerivative = 0 :=
    nativeCompact_exact_coclosed_eq_zero (k:=0) (l:=3) b₄ ha rfl g.metric hm
      _ I₀ (realExteriorDerivative_isSmooth _ hIs) hIs rfl hDI
  have hE₁ : complexFormReal f.exteriorDerivative = 0 :=
    (complexFormCoordinate_exteriorDerivative Complex.reCLM f hf).trans heR
  have hE₂ : complexFormImag f.exteriorDerivative = 0 :=
    (complexFormCoordinate_exteriorDerivative Complex.imCLM f hf).trans heI
  have hd : f.exteriorDerivative = 0 := by
    rw [← complexFormOfRealPair_real_imag f.exteriorDerivative,hE₁,hE₂]
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    change ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0
    simp
  rw [hp,hd]
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have he : ![v 0] = v := by
    funext i
    fin_cases i
    rfl
  rw [← he,projectZeroOne_apply]
  change ((0 : ℂ) + Complex.I * 0) / 2 = 0
  simp

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- Two genuine real scalar Poisson solutions give a smooth native
degree-zero potential whose literal Dolbeault derivative can be
subtracted from A to make both codifferentials zero. This does not
assert that the corrected form is d-closed or a Dolbeault class. -/
theorem nativeDolbeaultOne_coclosed_correction (w : SymplecticForm V₄ M)
    (g : SmoothRiemannianMetric V₄ M) (J : AlmostComplexStructure V₄ M)
    (hg : IsCompatibleTriple w g J) (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (ha : PositiveAtlas b₄ M)
    (A : ComplexForm V₄ M 1) (hA : A.IsSmooth) :
    ∃ (f : ComplexForm V₄ M 0) (B : ComplexForm V₄ M 1),
      f.IsSmooth ∧ B.IsSmooth ∧ IsDelBar (r:=0) (s:=0) J f B ∧
      δ₁ g.metric (complexFormReal (A-B)) = 0 ∧
      δ₁ g.metric (complexFormImag (A-B)) = 0 := by
  let G := G₀ w g J hg ha
  let Aᵣ : O := ⟨complexFormReal A,complexFormCoordinate_smooth _ A hA⟩
  let Aᵢ : O := ⟨complexFormImag A,complexFormCoordinate_smooth _ A hA⟩
  obtain ⟨u,hu⟩ := nativeHistoricalScalarPoisson_hasSmoothSolution G ((2 : ℝ) • Aᵣ)
  obtain ⟨v,hv⟩ := nativeHistoricalScalarPoisson_hasSmoothSolution G ((2 : ℝ) • Aᵢ)
  have hδr : Δ₀ g.metric u.val = (2 : ℝ) • δ₁ g.metric Aᵣ.val := by
    have he := (historicalScalarDeltaD_eq_delta_iff_native G _ u).mpr hu
    change δS G (scalarD u) = δS G ((2 : ℝ) • Aᵣ) at he
    rw [map_smul] at he
    exact (historicalScalarDeltaD_eq_nativeLaplacian G u).symm.trans
      (congrArg (fun x : Z => x.val) he)
  have hδi : Δ₀ g.metric v.val = (2 : ℝ) • δ₁ g.metric Aᵢ.val := by
    have he := (historicalScalarDeltaD_eq_delta_iff_native G _ v).mpr hv
    change δS G (scalarD v) = δS G ((2 : ℝ) • Aᵢ) at he
    rw [map_smul] at he
    exact (historicalScalarDeltaD_eq_nativeLaplacian G v).symm.trans
      (congrArg (fun x : Z => x.val) he)
  let f := complexFormOfRealPair u.val v.val
  have hf : f.IsSmooth := complexFormOfRealPair_smooth _ _ u.property v.property
  let B := projectZeroOne J f.exteriorDerivative
  have hB : B.IsSmooth := projectZeroOne_isSmooth J _ (exteriorDerivative_isSmooth _ hf)
  have hdel : IsDelBar (r:=0) (s:=0) J f B :=
    (isDelBar_zero_iff_projectZeroOne J f B).mpr rfl
  obtain ⟨hR,hI⟩ := nativeDelta_projectZeroOne_d w g J hg ho ha f hf
  have huf : complexFormReal f = u.val := complexFormReal_ofRealPair _ _
  have hvf : complexFormImag f = v.val := complexFormImag_ofRealPair _ _
  rw [huf,hδr,← mul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul] at hR
  rw [hvf,hδi,← mul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul] at hI
  refine ⟨f,B,hf,hB,hdel,?_,?_⟩
  · let Bᵣ : O := ⟨complexFormReal B,complexFormCoordinate_smooth _ B hB⟩
    change δ₁ g.metric (complexFormCoordinate Complex.reCLM (A-B)) = 0
    rw [complexFormCoordinate_sub]
    change δ₁ g.metric (Aᵣ.val - Bᵣ.val) = 0
    exact (deltaCoordinate_sub G Aᵣ Bᵣ).trans (sub_eq_zero.mpr hR.symm)
  · let Bᵢ : O := ⟨complexFormImag B,complexFormCoordinate_smooth _ B hB⟩
    change δ₁ g.metric (complexFormCoordinate Complex.imCLM (A-B)) = 0
    rw [complexFormCoordinate_sub]
    change δ₁ g.metric (Aᵢ.val - Bᵢ.val) = 0
    exact (deltaCoordinate_sub G Aᵢ Bᵢ).trans (sub_eq_zero.mpr hI.symm)

end CannasHarness.Smooth.Ch17DolbeaultScalarCorrection
