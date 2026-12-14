import CannasHarness.Chapter11HoferNativeBishopGivenFarC0WholePlaneC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Metric Manifold Function Topology
open scoped ContDiff Topology Manifold
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
  Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ

theorem actual_audit_original_given_far_C0_same_whole_plane_actual_C1
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    {r : ℝ} {ι : P→M} {K : Set P}
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→ℝ×V) (hg : Continuous g)
    (hC0 : TendstoLocallyUniformly (fun n=>nativeBishopAffineObserved j
      (Bishop.projection (κ n+S.tail)) (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))) g atTop)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJJ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p)
      (extChartAt 𝓘(ℝ,E) p).target)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let Q := fun n=>nativeBishopAffineObserved j
      (Bishop.projection (κ n+S.tail)) (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    ∃ v : P→M,(∀ z,j (v z)=(g z).2) ∧ ContDiff ℝ 1 g ∧
      ContMDiff 𝓘(ℝ,P) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E)) 1 (fun z=>((g z).1,v z)) ∧
      (∀ z,CylindricalCRAt α X (J (v z)) v (fun y=>(g y).1) z) ∧ (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧
      ∀ L : ℝ,
        (∀ᶠ n in atTop,closedBall (0:P) L⊆
          nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) ∧
        TendstoUniformlyOn Q g atTop (closedBall (0:P) L) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (Q n)) (fderiv ℝ g) atTop (closedBall (0:P) L) := by
  intro Q
  obtain ⟨v,h,h₀⟩ := actual_native_bishop_upgrade_given_far_C0_diagonal_whole_plane_C1
    Bishop hr j hj hInj S κ g hg hC0 hW hα hX hJ hJJ hJs hPos hV hι hK hKV
  refine ⟨v,h.actual_observation,h.observed_C1,h.native_C1,h.signed_native_CR,h₀,?_⟩
  intro L
  exact ⟨h.original_domains_compact _ (isCompact_closedBall _ _),h.observed_values_compact _
    (isCompact_closedBall _ _),h.observed_operators_compact _ (isCompact_closedBall _ _)⟩

#print axioms actual_audit_original_given_far_C0_same_whole_plane_actual_C1
