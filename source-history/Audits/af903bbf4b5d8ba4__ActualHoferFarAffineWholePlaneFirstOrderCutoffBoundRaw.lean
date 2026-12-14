import CannasHarness.Chapter11HoferNativeBishopGivenFarC1OriginalCutoffsBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19700000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Metric Manifold Function Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
  Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ

theorem actual_audit_far_affine_same_whole_plane_signed_first_order_cutoff_fatou
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    {r : ℝ} {ι : P→M} {K : Set P}
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→ℝ×V) (v : P→M)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g v α X J)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    cap<(∞:ℝ≥0∞) ∧
    ∀ c : AdmissibleHoferCutoff,
      let d := nativeBubbleCutoffJet α v b c
      let D := fun n z=>actualHoferDensity α (u n) (a n) c.toFun z
      (∀ z,let w := reebProjection α X (v z) (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E) v z (1,0))
        d z=deriv c.toFun (b z)*((fderiv ℝ b z (1,0))^2+(fderiv ℝ b z (0,1))^2)+
          c.toFun (b z)*Form.eval₂ (Form.exteriorDerivative α) (v z) w (J (v z) w)) ∧
      (∀ z,0≤d z ∧ Tendsto (fun n=>(U n).indicator (fun y=>ENNReal.ofReal (D n y)) z)
        atTop (𝓝 (ENNReal.ofReal (d z)))) ∧
      (∫⁻ z,ENNReal.ofReal (d z) ∂volume)≤
        liminf (fun n=>∫⁻ z in U n,ENNReal.ofReal (D n z) ∂volume) atTop ∧
      (∫⁻ z,ENNReal.ofReal (d z) ∂volume)≤cap := by
  intro u a U b cap
  obtain ⟨hFin,_,h⟩ := actual_native_bishop_given_far_whole_plane_C1_each_original_cutoff_bounded
    Bishop hr j hj hInj S κ g v hW hWhole hα hX hPos hV hι hK hKV
  refine ⟨hFin,?_⟩
  intro c d D
  exact ⟨fun z=>native_bishop_C1_original_cutoff_jet_signed_identity α X hX J v b c z
    (hWhole.signed_native_CR z),h c⟩

#print axioms actual_audit_far_affine_same_whole_plane_signed_first_order_cutoff_fatou
