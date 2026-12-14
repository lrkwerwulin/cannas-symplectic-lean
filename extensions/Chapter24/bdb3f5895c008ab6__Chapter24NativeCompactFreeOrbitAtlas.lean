import CannasHarness.Chapter24ActualFirstOrbitSmoothAtlas
import CannasHarness.Chapter24ActualOrbitCInfinityChange
import CannasHarness.Chapter24ActualFreeOrbitGenerator

/-! A common-model atlas on the literal orbit quotient of a compact
Lie group acting freely. It assembles the exact native IFT, compact
saturation, inverse and overlap providers on the actual carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeCompactFreeOrbit
open Ch24ActualFreeOrbit Ch23ActualOrbit Ch24ActualFirstOrbitSmoothAtlas
open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualSaturatedInverseWindow Ch24ActualSaturatedSmoothInverse
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitPatchCoordinates Ch24ActualOrbitCInfinityChange
open Ch24ActualOrbitCommonModel Ch24ActualOrbitCommonRecharted

variable {C K H X : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace C H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace X] [T2Space X] [ChartedSpace K X] [IsManifold 𝓘(ℝ,K) ∞ X]
  (a : SmoothAction C H K X)
  (hf : ∀ (g : H) (x : X), a.action g x = x → g = 1)

local notation "S" => nativeActionSliceGenerator a
local notation "Q" => NativeActionOrbitQuotient a
local notation "q" => nativeActionOrbitProjection a
local notation "F" => NativeOrbitCommonCoordinates C K

omit [CompactSpace H] [T2Space X] in
include hf in
theorem native_compactFreeOrbit_generator_injective (p : X) : Injective (S p) :=
  actualFreeOrbitGenerator_injective a p (fun g ↦ hf g p)

include hf in
/-- The same actual local product integrated over the entire group
orbit, with a true C∞ inverse and valid quotient chart at the class. -/
theorem native_compactFreeOrbit_patch_exists (p : X) :
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C H V
    ∃ s : NativeOrbitAtlasPatch (V := V) a, q p ∈ s.patch.chart.source := by
  let V := actualSliceComplement (S p)
  letI := nativeActionSliceProductCharts C H V
  let T := (actualSliceComplement (S p)).subtypeL
  let Φ := nativeActionSliceMap a p T
  obtain ⟨e,B,R,h0,hDom,hE,hBase,hR,hInj⟩ :=
    native_actionSaturated_inverse_window a p
      (native_compactFreeOrbit_generator_injective a hf p) (fun n ↦ hf n p)
  obtain ⟨d,hd⟩ := native_actionSaturated_diffeomorph_from_window a p e B R hDom hE hBase hR hInj
  have hSat (g : H) : a.action g '' (R : Set X) = R := by
    rw [hR]
    ext y
    constructor
    · rintro ⟨x,⟨⟨m,v⟩,hv,rfl⟩,rfl⟩
      exact ⟨(g*m,v),⟨mem_univ _,hv.2⟩,a.mul g m (nativeSliceParameter p T v)⟩
    · rintro ⟨⟨m,v⟩,hv,rfl⟩
      refine ⟨Φ (g⁻¹*m,v),⟨(g⁻¹*m,v),⟨mem_univ _,hv.2⟩,rfl⟩,?_⟩
      change a.action g (a.action (g⁻¹*m) (nativeSliceParameter p T v)) =
        a.action m (nativeSliceParameter p T v)
      rw [← a.mul,← mul_assoc,mul_inv_cancel,one_mul]
  have hEq (g : H) (z : nativeSaturatedProductDomain (H := H) B) :
      (d (nativeOrbitProductLeft B g z)).val = a.action g (d z).val :=
    (hd (nativeOrbitProductLeft B g z)).trans
      ((a.mul g z.val.1 (nativeSliceParameter p T z.val.2)).trans
        (congrArg (a.action g) (hd z).symm))
  let c := nativeOrbitPatchChartOfProduct a B R d.toHomeomorph hEq ⟨⟨0,h0⟩⟩
  have hc : q p ∈ c.chart.source := by
    rw [c.source_eq]
    have hp : p ∈ (R : Set X) := by
      rw [hR]
      exact ⟨(1,0),⟨mem_univ _,h0⟩,native_actionSlice_base a p T⟩
    exact ⟨p,hp,rfl⟩
  exact ⟨⟨B,R,d,c,hSat⟩,hc⟩

/-- Retain the exact saturated diffeomorphism, not only an
abstract chart whose projection relation would need reproving. -/
def nativeCompactFreeOrbitPatch (p : X) :
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C H V
    {s : NativeOrbitAtlasPatch (V := V) a // q p ∈ s.patch.chart.source} := by
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p))
  exact ⟨Classical.choose (native_compactFreeOrbit_patch_exists a hf p),
    Classical.choose_spec (native_compactFreeOrbit_patch_exists a hf p)⟩

local notation "P" => nativeCompactFreeOrbitPatch a hf
def nativeCompactFreeOrbitCoordinates (p : X) : actualSliceComplement (S p) ≃L[ℝ] F :=
  nativeOrbitComplementEuclideanEquiv (S p) (native_compactFreeOrbit_generator_injective a hf p)

local notation "L" => nativeCompactFreeOrbitCoordinates a hf

def nativeCompactFreeOrbitChart (p : X) : OpenPartialHomeomorph Q F := by
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p))
  exact nativeOrbitRechart (P p).val.patch.chart (L p)

theorem native_compactFreeOrbitChart_contains (p : X) :
    q p ∈ (nativeCompactFreeOrbitChart a hf p).source := by
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p))
  exact (P p).property

theorem native_compactFreeOrbitCharts_cover (y : Q) :
    ∃ p : X, y ∈ (nativeCompactFreeOrbitChart a hf p).source := by
  obtain ⟨p,rfl⟩ := (nativeActionOrbitProjection_openQuotient a).surjective y
  exact ⟨p,native_compactFreeOrbitChart_contains a hf p⟩

theorem native_compactFreeOrbitCharts_change (p₁ p₂ : X) :
    let c := nativeCompactFreeOrbitChart a hf
    ContDiffOn ℝ ∞ ((c p₁).symm.trans (c p₂)) ((c p₁).symm.trans (c p₂)).source := by
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p₁))
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p₂))
  let s₁ := (P p₁).val
  let s₂ := (P p₂).val
  have h := native_orbitPatch_transition_contDiffOn a s₁.B s₁.R s₂.B s₂.R
    s₁.product s₂.product s₁.patch s₂.patch s₂.saturated
  exact nativeOrbitRechart_change_contDiffOn s₁.patch.chart s₂.patch.chart (L p₁) (L p₂) h

/-- The charted space is on the original inherited quotient
topology, with no altered definitions of orbit equivalence. -/
@[reducible]
def nativeCompactFreeOrbitChartedSpace : ChartedSpace F Q :=
  indexedChartedSpace (nativeCompactFreeOrbitChart a hf) (native_compactFreeOrbitCharts_cover a hf)

theorem nativeCompactFreeOrbitIsManifold :
    letI := nativeCompactFreeOrbitChartedSpace a hf
    IsManifold 𝓘(ℝ,F) ∞ Q :=
  indexedIsManifold (nativeCompactFreeOrbitChart a hf)
    (native_compactFreeOrbitCharts_cover a hf) (native_compactFreeOrbitCharts_change a hf)

#print axioms native_compactFreeOrbit_generator_injective
#print axioms native_compactFreeOrbit_patch_exists
#print axioms nativeCompactFreeOrbitPatch
#print axioms native_compactFreeOrbitCharts_cover
#print axioms native_compactFreeOrbitCharts_change
#print axioms nativeCompactFreeOrbitChartedSpace
#print axioms nativeCompactFreeOrbitIsManifold
end CannasHarness.Smooth.Ch24NativeCompactFreeOrbit

