import CannasHarness.Chapter30MarkedInvariantAffineDifference
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual relative pencil on the represented invariant affine
chart. Its operator-norm invertible locus is open; the simultaneous
time window is the true spatial core of this locus over a compact
clock, not a collection of time-indexed candidate neighborhoods. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 680000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "Clock" => (X × ℝ)

def markedTwoLeftNondegenerate (B : Two) : Prop :=
  ∀ u : X, (∀ v : X, B ![u,v] = 0) → u = 0

theorem markedTwoLeftNondegenerate_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]
    (B : Two) : markedTwoLeftNondegenerate B ↔ (markedTwoContract B).IsInvertible := by
  constructor
  · intro hB
    let D : Module.Dual ℝ X ≃ₗ[ℝ] Cov := LinearMap.toContinuousLinearMap
    letI : FiniteDimensional ℝ Cov :=
      FiniteDimensional.of_injective D.symm.toLinearMap D.symm.injective
    have hdim : Module.finrank ℝ X = Module.finrank ℝ Cov :=
      (Subspace.dual_finrank_eq (K := ℝ) (V := X)).symm.trans D.finrank_eq
    have hi : Function.Injective (markedTwoContract B) := by
      intro u v he
      have hz : (markedTwoContract B) (u-v) = 0 := by rw [map_sub,he,sub_self]
      have hh := hB (u-v) (fun w => by
        rw [← markedTwoContract_apply, hz]; rfl)
      exact sub_eq_zero.mp hh
    let e := (markedTwoContract B).toLinearMap.linearEquivOfInjective hi hdim
    exact ⟨e.toContinuousLinearEquiv,rfl⟩
  · intro h u hu
    apply h.injective
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro v
    rw [markedTwoContract_apply,zero_apply]
    exact hu v

def markedAffinePencil (B δ : X → Two) (z : Clock) : Two := B z.1 + z.2 • δ z.1

theorem markedAffinePencil_slots (B δ : X → Two) (p : X) (t : ℝ) (u v : X) :
    markedAffinePencil B δ (p,t) ![u,v] = B p ![u,v] + t * δ p ![u,v] := by
  rw [markedAffinePencil,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply]
  rfl

theorem markedAffinePencil_zero (B δ : X → Two) (p : X) :
    markedAffinePencil B δ (p,0) = B p := by
  simp [markedAffinePencil]

theorem markedAffinePencil_one_pullback (f : X → Y) (B₀ : X → Two)
    (B₁ : Y → Y [⋀^Fin 2]→L[ℝ] ℝ) (p : X) :
    markedAffinePencil B₀ (markedTwoDifference f B₀ B₁) (p,1) = markedTwoPullback f B₁ p := by
  simp [markedAffinePencil,markedTwoDifference,add_sub_cancel]

theorem markedAffinePencil_smoothOn {B δ : X → Two} {U : Set X}
    (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U) :
    ContDiffOn ℝ ∞ (markedAffinePencil B δ) (U ×ˢ (univ : Set ℝ)) := by
  have hs : MapsTo (Prod.fst : Clock → X) (U ×ˢ (univ : Set ℝ)) U := fun _ h => h.1
  exact (hB.comp contDiff_fst.contDiffOn hs).add
    (contDiff_snd.contDiffOn.smul (hδ.comp contDiff_fst.contDiffOn hs))

theorem markedAffinePencil_timeDerivative (B δ : X → Two) (p : X) (t : ℝ) :
    HasDerivAt (fun s => markedAffinePencil B δ (p,s)) (δ p) t := by
  simpa only [markedAffinePencil,id_eq,one_smul] using
    (((hasDerivAt_id t).smul_const (δ p)).const_add (B p))

theorem markedAffinePencil_exterior {B δ : X → Two} {p : X} (t : ℝ)
    (hB : DifferentiableAt ℝ B p) (hδ : DifferentiableAt ℝ δ p) :
    markedExteriorTwo (fun q => markedAffinePencil B δ (q,t)) p =
      markedExteriorTwo B p + t • markedExteriorTwo δ p := by
  have hD : HasFDerivAt (fun q => B q + t • δ q)
      (fderiv ℝ B p + t • fderiv ℝ δ p) p :=
    hB.hasFDerivAt.add (hδ.hasFDerivAt.const_smul t)
  let C := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ X ℝ
  change C (fderiv ℝ (fun q => B q + t • δ q) p) =
    C (fderiv ℝ B p) + t • C (fderiv ℝ δ p)
  rw [hD.fderiv,map_add,map_smul]

def markedPencilFlat (B δ : X → Two) (z : Clock) : X →L[ℝ] Cov :=
  markedTwoContract (markedAffinePencil B δ z)

theorem markedPencilFlat_smoothOn {B δ : X → Two} {U : Set X}
    (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U) :
    ContDiffOn ℝ ∞ (markedPencilFlat B δ) (U ×ˢ (univ : Set ℝ)) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Two) (F := X →L[ℝ] Cov)
    markedTwoContract).fun_comp_contDiffOn (markedAffinePencil_smoothOn hB hδ)

def markedPencilLocus (B δ : X → Two) (U : Set X) : Set Clock :=
  (U ×ˢ (univ : Set ℝ)) ∩ {z | (markedPencilFlat B δ z).IsInvertible}

theorem markedPencilLocus_isOpen [CompleteSpace E] [CompleteSpace N]
    {B δ : X → Two} {U : Set X} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U) :
    IsOpen (markedPencilLocus B δ U) := by
  exact (markedPencilFlat_smoothOn hB hδ).continuousOn.isOpen_inter_preimage
    (hU.prod isOpen_univ) ContinuousLinearEquiv.isOpen

def markedCompactClockCore (D : Set Clock) (K : Set ℝ) : Set X :=
  {p | ∀ t ∈ K, (p,t) ∈ D}

omit [NormedSpace ℝ E] [NormedSpace ℝ N] in
theorem markedCompactClockCore_isOpen {D : Set Clock} {K : Set ℝ}
    (hD : IsOpen D) (hK : IsCompact K) :
    IsOpen (markedCompactClockCore D K) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K × X → Clock := fun z => (z.2,z.1.val)
  have hF : Continuous F :=
    continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
  have he : (markedCompactClockCore D K)ᶜ =
      (Prod.snd : K × X → X) '' (F ⁻¹' Dᶜ) := by
    ext p
    constructor
    · intro hp
      have hf : ¬ ∀ t ∈ K, (p,t) ∈ D := hp
      push Not at hf
      obtain ⟨t,ht,hn⟩ := hf
      exact ⟨(⟨t,ht⟩,p),hn,rfl⟩
    · rintro ⟨⟨t,p'⟩,ht,rfl⟩ hp
      exact ht (hp t.val t.property)
  apply isClosed_compl_iff.mp
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (hD.isClosed_compl.preimage hF)

section Action
variable {G : Type*} [Group G]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "R" => (splitLinearRepresentation ρ η)

theorem markedAffinePencil_invariant {B δ : X → Two} {U : Set X}
    (hB : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, B (R g p) ![R g u,R g v] = B p ![u,v])
    (hδ : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, δ (R g p) ![R g u,R g v] = δ p ![u,v])
    (g : G) {p : X} (hp : p ∈ U) (t : ℝ) (u v : X) :
    markedAffinePencil B δ (R g p,t) ![R g u,R g v] = markedAffinePencil B δ (p,t) ![u,v] := by
  rw [markedAffinePencil_slots,markedAffinePencil_slots,hB g p hp,hδ g p hp]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]

theorem markedPencilLocus_invariant {B δ : X → Two} {U : Set X}
    (hU : ∀ g : G, MapsTo (R g) U U)
    (hB : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, B (R g p) ![R g u,R g v] = B p ![u,v])
    (hδ : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, δ (R g p) ![R g u,R g v] = δ p ![u,v])
    (g : G) {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ U) :
    (R g p,t) ∈ markedPencilLocus B δ U := by
  refine ⟨⟨hU g hp.1.1,mem_univ _⟩,?_⟩
  apply (markedTwoLeftNondegenerate_iff _).1
  intro w hw
  obtain ⟨u,rfl⟩ := (R g).surjective w
  have hu : u = 0 := (markedTwoLeftNondegenerate_iff _).2 hp.2 u (fun v => by
    rw [← markedAffinePencil_invariant ρ η hB hδ g hp.1.1 t u v]
    exact hw (R g v))
  rw [hu,map_zero]

/-- One genuine invariant spatial window for a clock including the
unit interval in its interior. It retains exactly the original marked
points when the original left contraction is nondegenerate there. -/
theorem markedAffineUniformBufferedPencil {B δ : X → Two} {U : Set X}
    (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U)
    (hInv : ∀ g : G, MapsTo (R g) U U)
    (hBInv : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, B (R g p) ![R g u,R g v] = B p ![u,v])
    (hδInv : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, δ (R g p) ![R g u,R g v] = δ p ![u,v])
    (hz : ∀ x : E, (x,(0:N)) ∈ U → δ (x,0) = 0)
    (hnd : ∀ x : E, (x,(0:N)) ∈ U → markedTwoLeftNondegenerate (B (x,0))) :
    let D := markedPencilLocus B δ U
    let K := Icc (-1:ℝ) 2
    let V := markedCompactClockCore D K
    IsOpen D ∧ IsOpen V ∧ V ⊆ U ∧
      (∀ x : E, (x,(0:N)) ∈ V ↔ (x,(0:N)) ∈ U) ∧
      (∀ g : G, MapsTo (R g) V V) ∧ V ×ˢ K ⊆ D := by
  let D := markedPencilLocus B δ U
  let K := Icc (-1:ℝ) 2
  let V := markedCompactClockCore D K
  have hD : IsOpen D := markedPencilLocus_isOpen hU hB hδ
  have hV : IsOpen V := markedCompactClockCore_isOpen hD isCompact_Icc
  have hsub : V ⊆ U := fun p hp => (hp 0 (by norm_num [K])).1.1
  refine ⟨hD,hV,hsub,fun x => ⟨fun hx => hsub hx,?_⟩,?_,fun z hz' => hz'.1 z.2 hz'.2⟩
  · intro hx t _
    refine ⟨⟨hx,mem_univ _⟩,?_⟩
    change (markedTwoContract (B (x,0)+t • δ (x,0))).IsInvertible
    rw [hz x hx,smul_zero,add_zero]
    exact (markedTwoLeftNondegenerate_iff _).1 (hnd x hx)
  · intro g p hp t ht
    exact markedPencilLocus_invariant ρ η hInv hBInv hδInv g (hp t ht)

end Action
end Cannas.ActualCoisotropicAffine
