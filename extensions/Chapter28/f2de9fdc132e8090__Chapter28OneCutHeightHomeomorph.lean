import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Ring.Real

/-! An ACTUAL one-height-cut OpenPartialHomeomorph with its actual
piecewise inverse. Both maps agree on an actual open height collar.
Full source/target bands and local forward/inverse germs are proved.
No global comparison, inverse or gluing law is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28OneCutHeightHomeomorph
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Actual height-preserving partial homeomorphism over a FULL open real
height band. Native smooth/symplectic fields are added separately. -/
structure HeightBandHomeomorph (H : M → ℝ) (K : N → ℝ) where
  domain : Set ℝ
  domain_open : IsOpen domain
  map : OpenPartialHomeomorph M N
  source_band : map.source = H ⁻¹' domain
  target_band : map.target = K ⁻¹' domain
  moment : ∀ x ∈ map.source, K (map x) = H x

def cutDomain (A B : Set ℝ) (c : ℝ) : Set ℝ := (Iic c).ite A B

@[simp] theorem mem_cutDomain (A B : Set ℝ) (c t : ℝ) :
    t ∈ cutDomain A B c ↔ (t ≤ c ∧ t ∈ A) ∨ (¬t ≤ c ∧ t ∈ B) := by
  simp only [cutDomain,Set.ite,mem_union,mem_inter_iff,mem_Iic,Set.mem_sdiff]
  tauto

/-- The domain after the height cut is actually OPEN, including the cut. -/
theorem isOpen_cutDomain {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (c : ℝ) (hcA : c ∈ A) (hcB : c ∈ B) : IsOpen (cutDomain A B c) := by
  apply hA.ite hB
  rw [frontier_Iic]
  ext t
  simp only [mem_inter_iff,mem_singleton_iff]
  constructor <;> rintro ⟨_,rfl⟩
  · exact ⟨hcB,rfl⟩
  · exact ⟨hcA,rfl⟩

/-- The inverse preserves the same original height, with no inverse
moment equality supplied separately. -/
theorem inverse_height {H : M → ℝ} {K : N → ℝ} (C : HeightBandHomeomorph H K)
    {y : N} (hy : y ∈ C.map.target) : H (C.map.symm y) = K y := by
  have hm := C.moment (C.map.symm y) (C.map.map_target hy)
  rw [C.map.right_inv hy] at hm
  exact hm.symm

/-- Agreement of actual maps on a FULL height collar forces agreement
of their actual inverses on the SAME full target height collar. -/
theorem inverse_agreement {H : M → ℝ} {K : N → ℝ} (C D : HeightBandHomeomorph H K)
    (V : Set ℝ) (hV : V ⊆ C.domain ∩ D.domain)
    (he : EqOn C.map D.map (H ⁻¹' V)) : EqOn C.map.symm D.map.symm (K ⁻¹' V) := by
  intro y hy
  have hyC : y ∈ C.map.target := C.target_band.symm ▸ (hV hy).1
  have hyD : y ∈ D.map.target := D.target_band.symm ▸ (hV hy).2
  let x := C.map.symm y
  have hxC : x ∈ C.map.source := C.map.map_target hyC
  have hxV : H x ∈ V := (inverse_height C hyC).symm ▸ hy
  have hxD : x ∈ D.map.source := D.source_band.symm ▸ (hV hxV).2
  have heq : D.map x = y := (he hxV).symm.trans (C.map.right_inv hyC)
  exact (D.map.left_inv hxD).symm.trans (congrArg D.map.symm heq)

/-- CONSTRUCT the actual native piecewise partial homeomorphism. The
actual inverse is the piecewise inverse at the TARGET height cut. -/
def oneCut {H : M → ℝ} {K : N → ℝ} (hH : Continuous H) (_hK : Continuous K)
    (C D : HeightBandHomeomorph H K) (c : ℝ) (V : Set ℝ)
    (hc : c ∈ V) (hV : V ⊆ C.domain ∩ D.domain)
    (he : EqOn C.map D.map (H ⁻¹' V)) : HeightBandHomeomorph H K := by
  classical
  let S := H ⁻¹' Iic c
  let T := K ⁻¹' Iic c
  have hiC : C.map.IsImage S T := by
    intro x hx
    change K (C.map x) ≤ c ↔ H x ≤ c
    rw [C.moment x hx]
  have hiD : D.map.IsImage S T := by
    intro x hx
    change K (D.map x) ≤ c ↔ H x ≤ c
    rw [D.moment x hx]
  have hBoundary (x : M) (hx : x ∈ frontier S) : H x = c :=
    mem_singleton_iff.mp (frontier_Iic_subset c ((hH.frontier_preimage_subset (Iic c)) hx))
  have hBoundarySources (x : M) (hx : x ∈ frontier S) : x ∈ C.map.source ∧ x ∈ D.map.source := by
    have hxV : H x ∈ V := (hBoundary x hx).symm ▸ hc
    exact ⟨C.source_band.symm ▸ (hV hxV).1,D.source_band.symm ▸ (hV hxV).2⟩
  have hSrc : C.map.source ∩ frontier S = D.map.source ∩ frontier S := by
    ext x
    exact ⟨fun hx ↦ ⟨(hBoundarySources x hx.2).2,hx.2⟩,
      fun hx ↦ ⟨(hBoundarySources x hx.2).1,hx.2⟩⟩
  have hEq : EqOn C.map D.map (C.map.source ∩ frontier S) := by
    intro x hx
    apply he
    change H x ∈ V
    exact (hBoundary x hx.2).symm ▸ hc
  let e := C.map.piecewise D.map S T hiC hiD hSrc hEq
  have hSource : e.source = H ⁻¹' cutDomain C.domain D.domain c := by
    ext x
    change x ∈ S.ite C.map.source D.map.source ↔ H x ∈ cutDomain C.domain D.domain c
    rw [C.source_band,D.source_band,mem_cutDomain]
    simp only [Set.ite,mem_union,mem_inter_iff,mem_preimage,Set.mem_sdiff,S,mem_Iic]
    tauto
  have hTarget : e.target = K ⁻¹' cutDomain C.domain D.domain c := by
    ext y
    change y ∈ T.ite C.map.target D.map.target ↔ K y ∈ cutDomain C.domain D.domain c
    rw [C.target_band,D.target_band,mem_cutDomain]
    simp only [Set.ite,mem_union,mem_inter_iff,mem_preimage,Set.mem_sdiff,T,mem_Iic]
    tauto
  refine ⟨cutDomain C.domain D.domain c,
    isOpen_cutDomain C.domain_open D.domain_open c (hV hc).1 (hV hc).2,
    e,hSource,hTarget,?_⟩
  intro x hx
  have hx' : H x ∈ cutDomain C.domain D.domain c := by
    have hh : x ∈ H ⁻¹' cutDomain C.domain D.domain c := hSource ▸ hx
    exact hh
  rcases (mem_cutDomain _ _ _ _).mp hx' with h|h
  · change K (if H x ≤ c then C.map x else D.map x) = H x
    rw [if_pos h.1]
    exact C.moment x (C.source_band.symm ▸ h.2)
  · change K (if H x ≤ c then C.map x else D.map x) = H x
    rw [if_neg h.1]
    exact D.moment x (D.source_band.symm ▸ h.2)

@[simp] theorem oneCut_apply {H : M → ℝ} {K : N → ℝ} (hH : Continuous H) (hK : Continuous K)
    (C D : HeightBandHomeomorph H K) (c : ℝ) (V : Set ℝ)
    (hc : c ∈ V) (hV : V ⊆ C.domain ∩ D.domain)
    (he : EqOn C.map D.map (H ⁻¹' V)) (x : M) :
    (oneCut hH hK C D c V hc hV he).map x = if H x ≤ c then C.map x else D.map x := rfl

@[simp] theorem oneCut_inverse_apply {H : M → ℝ} {K : N → ℝ} (hH : Continuous H) (hK : Continuous K)
    (C D : HeightBandHomeomorph H K) (c : ℝ) (V : Set ℝ)
    (hc : c ∈ V) (hV : V ⊆ C.domain ∩ D.domain)
    (he : EqOn C.map D.map (H ⁻¹' V)) (y : N) :
    (oneCut hH hK C D c V hc hV he).map.symm y = if K y ≤ c then C.map.symm y else D.map.symm y := rfl

/-- At each point in the full cut source, the piecewise map equals one
of the actual smooth pieces on an ACTUAL whole neighborhood, including
at the cut. This germ result will prove smoothness and form pullback. -/
theorem piecewise_height_local_germ {X Y : Type*} [TopologicalSpace X]
    (H : X → ℝ) (hH : Continuous H) (A B : Set ℝ) (c : ℝ)
    (V : Set ℝ) (hVo : IsOpen V) (hc : c ∈ V) (hV : V ⊆ A ∩ B)
    (f g : X → Y) (he : EqOn f g (H ⁻¹' V)) (x : X)
    (hx : H x ∈ cutDomain A B c) :
    (H x ∈ A ∧ (fun y ↦ if H y ≤ c then f y else g y) =ᶠ[nhds x] f) ∨
      (H x ∈ B ∧ (fun y ↦ if H y ≤ c then f y else g y) =ᶠ[nhds x] g) := by
  classical
  rcases lt_trichotomy (H x) c with hlt|heq|hgt
  · have hxA : H x ∈ A := by
      rcases (mem_cutDomain _ _ _ _).mp hx with h|h
      · exact h.2
      · exact False.elim (h.1 hlt.le)
    refine Or.inl ⟨hxA,?_⟩
    filter_upwards [(isOpen_lt hH continuous_const).mem_nhds hlt] with y hy
    exact if_pos hy.le
  · have hxV : H x ∈ V := heq.symm ▸ hc
    refine Or.inl ⟨(hV hxV).1,?_⟩
    filter_upwards [(hVo.preimage hH).mem_nhds hxV] with y hy
    by_cases hle : H y ≤ c
    · exact if_pos hle
    · rw [if_neg hle]
      exact (he hy).symm
  · have hxB : H x ∈ B := by
      rcases (mem_cutDomain _ _ _ _).mp hx with h|h
      · exact False.elim ((not_le_of_gt hgt) h.1)
      · exact h.2
    refine Or.inr ⟨hxB,?_⟩
    filter_upwards [(isOpen_lt continuous_const hH).mem_nhds hgt] with y hy
    exact if_neg (not_le_of_gt hy)

end CannasHarness.Chapter28OneCutHeightHomeomorph
