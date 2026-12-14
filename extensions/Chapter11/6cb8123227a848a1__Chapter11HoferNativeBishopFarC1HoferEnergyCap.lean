import CannasHarness.Chapter11HoferNativeEquivalentCutoffSuprema

/-! The same already extracted original far-affine plane has a
finite full first-order Hofer supremum, bounded by the liminf of
the actual original prelimit energies and their characteristic area.
The two genuine cutoff classes agree. Smooth exterior compatibility
is explicitly conditional on smoothness of this very same plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Metric Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_far_C1_whole_plane_hofer_suprema_bounded
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (v : P→M)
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
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let EH := nativeFirstOrderHoferEnergy α v b univ
    let EN := nativeEndNormalizedFirstOrderHoferEnergy α v b univ
    let L := liminf (fun n=>actualOpenDomainHoferEnergy α (u n) (a n) (U n)) atTop
    EH=EN ∧ EH≤L ∧ L≤cap ∧ cap<(∞:ℝ≥0∞) ∧
      ((ContMDiff IP IE ∞ v ∧ ContDiff ℝ ∞ b)→actualOpenDomainHoferEnergy α v b univ=EH) := by
  intro u a U b cap EH EN L
  have hAll (n : ℕ) := actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
    Bishop hr S (κ n) hα hX hPos hV hι hK hKV
  have hU : ∀ n,IsOpen (U n) := fun n=>(hAll n).1
  have hUj : ∀ n,ContMDiffOn IP IE ∞ (u n) (U n) := fun n=>(hAll n).2.1
  have hAj : ∀ n,ContDiffOn ℝ ∞ (a n) (U n) := fun n=>(hAll n).2.2.1
  have hCap : ∀ n,actualOpenDomainHoferEnergy α (u n) (a n) (U n)≤cap :=
    fun n=>(hAll n).2.2.2.2.2.1
  have hJ := (actual_native_bishop_given_far_whole_plane_C1_each_original_cutoff_bounded
    Bishop hr j hj hInj S κ g v hW hWhole hα hX hPos hV hι hK hKV).2.1
  have hEx (z : P) : ∀ᶠ n in atTop,z∈U n :=
    (hWhole.original_domains_compact ({z}:Set P) isCompact_singleton).mono (fun n hn=>hn (mem_singleton z))
  have hv : ContMDiff IP IE 1 v := contMDiff_snd.comp hWhole.native_C1
  have hb : ContDiff ℝ 1 b := contDiff_fst.comp hWhole.observed_C1
  refine ⟨native_first_order_hofer_energy_eq_end_normalized_of_C1 α hα v b univ hv hb,
    native_first_order_hofer_supremum_le_original_liminf α hα hU hEx hUj hAj hJ,?_,ENNReal.ofReal_lt_top,?_⟩
  · exact (liminf_le_liminf (Eventually.of_forall hCap)).trans_eq (liminf_const cap)
  · intro hs
    exact (native_first_order_hofer_energy_eq_actual_of_smooth α hα v b isOpen_univ
      hs.1.contMDiffOn hs.2.contDiffOn).symm

#print axioms actual_native_bishop_same_far_C1_whole_plane_hofer_suprema_bounded
end CannasHarness.Smooth.Ch11HoferNativeBubble
