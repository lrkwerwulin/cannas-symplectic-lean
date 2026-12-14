import CannasHarness.Chapter11HoferNativeSourceAtomForcesOriginalHorizontalArea

/-! Same original positive-depth Stieltjes witnesses, same physical seam
and same selected indices. The entire checked positive local limiting
action is a threshold for true original horizontal area in every fixed
source neighborhood. There is no universal quantization claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_original_horizontal_area_preserves_full_seam_action_threshold
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O) (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let C := nativeFixedCharacteristicContactArea α ι K
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (S.scale (m n))
        (nativeCayleyRadialDir (S.center (m n)))
      let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n+S.tail)) (e n)
      let a := fun z=>(B.originChart (g z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c₀ ∧ 2*ε*η≤c₀ ∧
      ∃ (v : ℕ→ℕ) (ν : Measure P) (p : P),StrictMono v ∧
        StrictMono (fun n=>m (v n)+S.tail) ∧
        IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
        nativeHoferCircleActionWeakLimit (fun n=>μ (v n)) ν ∧
        p∈nativeRoundBoundary r ∧ Tendsto (fun n=>e (v n) 0) atTop (𝓝 p) ∧
        c₀≤ν.real {p} ∧
        ∀ δ>0,∀ q<ν.real {p},∀ᶠ n in atTop,q<
          ∫ x in ball p δ∩nativeHoferRoundDisk r,
            nativeHalfHorizontalDensity α X (fun y w=>J y w) (F.projection (m (v n)+S.tail)) x := by
  obtain ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hSame,hLower,
    v,ν,p,hv,hOrig,hFin,hSupp,hMass,hW,hp,hConv,hAt,_⟩ :=
    B.actual_same_positive_depth_original_source_circle_has_atomic_weak_subsequence
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd
  let m := fun n=>σ (L.τ (ψ n+n₀))
  let a := fun z=>(B.originChart (g z)).1
  let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
  letI := hFin
  have hPositive : 0<c₀ := (show 0<2*ε*η by positivity).trans_le hLower
  have hAtReal : c₀≤ν.real {p} := by
    have hAt' : ENNReal.ofReal c₀≤ν {p} := hAt
    have h := ENNReal.toReal_mono (measure_ne_top ν {p}) hAt'
    rwa [ENNReal.toReal_ofReal hPositive.le] at h
  refine ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hSame,hPositive,hLower,
    v,ν,p,hv,hOrig,hFin,hSupp,hMass,hW,hp,hConv,hAtReal,?_⟩
  intro δ hδ q hq
  exact actual_native_bishop_source_atom_forces_same_original_horizontal_neighborhood_area
    F hr hα hX hJJ (native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict)
    hO hι hK hKO (fun n=>m (v n)+S.tail) (fun n=>S.center (m (v n)))
    (fun n=>S.scale (m (v n))) (fun n=>S.scale_pos (m (v n))) ν hW p hp δ hδ q hq

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_original_horizontal_area_preserves_full_seam_action_threshold
end CannasHarness.Smooth.Ch11HoferNativeBubble

