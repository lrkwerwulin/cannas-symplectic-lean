import CannasHarness.Chapter21ActualSmoothRealActionGenerator
import CannasHarness.Chapter18ClosedOneFormLocalPotentialAtlas
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Topology.LocallyConstant.Basic

/-! §24.1 p.147 b007, the missing uniqueness qualification. Actual
smooth complete Hamiltonian flows remember the potential only modulo a
locally constant function. The earlier Noether conservation criterion
and construction of complete actions are not repeated here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Filter Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch24ActualNoetherFiber
open Ch21RealAction Ch18PathPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private abbrev potentialJet (f : M → ℝ) (p : M) : E →L[ℝ] ℝ := mfderiv IM IR f p

def Generates (w : SymplecticForm E M) (A : RealActions E M) (f : M → ℝ) : Prop :=
  ∀ (p : M) (v : TangentSpace IM p),
    Form.eval₂ w.form p (infinitesimal A p) v = potentialJet (E := E) f p v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem differential_sub
    {f g : M → ℝ} (hf : ContMDiff IM IR ∞ f) (hg : ContMDiff IM IR ∞ g) (p : M) :
    potentialJet (E := E) (f - g) p = potentialJet (E := E) f p - potentialJet (E := E) g p :=
  mfderiv_sub (I := IM) (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))

theorem sameNativeFlow_locallyConstant {w : SymplecticForm E M} {A : RealActions E M}
    {f g : M → ℝ} (hf : ContMDiff IM IR ∞ f) (hg : ContMDiff IM IR ∞ g)
    (hA : Generates w A f) (hB : Generates w A g) :
    IsLocallyConstant (f - g) := by
  apply (IsLocallyConstant.iff_eventually_eq (f-g)).mpr
  intro p
  apply actual_zero_native_differential_locally_constant isOpen_univ (hf.sub hg).contMDiffOn _
    (mem_univ p)
  intro x _ v
  change potentialJet (E := E) (f-g) x v = 0
  rw [differential_sub hf hg]
  change potentialJet (E := E) f x v - potentialJet (E := E) g x v = 0
  rw [← hA x v,← hB x v,sub_self]

theorem locallyConstantDifference_sameNativeFlow [T2Space M]
    {w : SymplecticForm E M} {A B : RealActions E M} {f g : M → ℝ}
    (hf : ContMDiff IM IR ∞ f) (hg : ContMDiff IM IR ∞ g)
    (hA : Generates w A f) (hB : Generates w B g)
    (h : IsLocallyConstant (f - g)) :
    A = B := by
  apply (complete_field_action_equiv E M).symm.injective
  apply Subtype.ext
  funext p
  let X : E := infinitesimal A p
  let Y : E := infinitesimal B p
  have hE : (f-g) =ᶠ[𝓝 p] (fun _ => (f-g) p) := h.eventually_eq p
  have hD : potentialJet (E := E) (f-g) p = 0 := (hE.mfderiv_eq (I := IM) (I' := IR)).trans mfderiv_const
  rw [differential_sub hf hg] at hD
  have hfg : potentialJet (E := E) f p = potentialJet (E := E) g p := sub_eq_zero.mp hD
  change X = Y
  apply sub_eq_zero.mp
  apply w.isSymplectic.2.2 p (X-Y)
  intro v
  let L := (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p).curryLeft
  have hm := DFunLike.congr_fun (L.map_sub X Y) (![v] : Fin 1 → E)
  change Form.eval₂ w.form p (X-Y) v =
    Form.eval₂ w.form p X v - Form.eval₂ w.form p Y v at hm
  rw [hm,hA p v,hB p v,hfg,sub_self]

theorem sameNativeCompleteFlow_iff_locallyConstant [T2Space M]
    {w : SymplecticForm E M} {A B : RealActions E M} {f g : M → ℝ}
    (hf : ContMDiff IM IR ∞ f) (hg : ContMDiff IM IR ∞ g)
    (hA : Generates w A f) (hB : Generates w B g) :
    A = B ↔ IsLocallyConstant (f - g) :=
  ⟨fun he => sameNativeFlow_locallyConstant hf hg hA (he.symm ▸ hB),
    locallyConstantDifference_sameNativeFlow hf hg hA hB⟩

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

def InvariantPotential (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (A : RealActions E M) (f : M → ℝ) : Prop :=
  ContMDiff IM IR ∞ f ∧ (∀ g x, f (ψ.action g x) = f x) ∧ Generates w A f

theorem nativePotential_shift_constant {ψ : SmoothAction D G E M}
    {w : SymplecticForm E M} {A : RealActions E M} {f : M → ℝ}
    (h : InvariantPotential ψ w A f) (c : ℝ) :
    InvariantPotential ψ w A (f - fun _ => c) := by
  refine ⟨h.1.sub contMDiff_const,fun a p => ?_,fun p v => ?_⟩
  · change f (ψ.action a p) - c = f p - c
    rw [h.2.1 a p]
  · rw [h.2.2 p v]
    rw [differential_sub h.1 contMDiff_const]
    have hc : potentialJet (E := E) (fun _ : M => c) p = 0 := mfderiv_const
    rw [hc,sub_zero]

theorem nativeConnectedSymmetry_unique_normalized_potential [PreconnectedSpace M]
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {A : RealActions E M}
    {f : M → ℝ} (hf : InvariantPotential ψ w A f) (p₀ : M) :
    ∃! h : M → ℝ, InvariantPotential ψ w A h ∧ h p₀ = 0 := by
  let g := f - fun _ => f p₀
  have hg : InvariantPotential ψ w A g := nativePotential_shift_constant hf (f p₀)
  have hnorm : g p₀ = 0 := sub_self _
  refine ⟨g,⟨hg,hnorm⟩,?_⟩
  rintro h ⟨hh,h0⟩
  have hl := sameNativeFlow_locallyConstant hh.1 hg.1 hh.2.2 hg.2.2
  funext p
  have he := hl.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ p) (mem_univ p₀)
  change h p - g p = h p₀ - g p₀ at he
  rw [h0,hnorm,sub_zero] at he
  exact sub_eq_zero.mp he

variable (E M) in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
def identityRealAction : RealActions E M :=
  ⟨1,contMDiff_snd⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem identityRealAction_atTime (t : ℝ) (p : M) :
    atTime (identityRealAction E M) t p = p := rfl

theorem identityRealAction_has_every_constant_potential (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (c : ℝ) :
    InvariantPotential ψ w (identityRealAction E M) (fun _ => c) := by
  refine ⟨contMDiff_const,fun _ _ => rfl,fun p v => ?_⟩
  have hi : infinitesimal (identityRealAction E M) p = 0 := by
    unfold infinitesimal
    simp only [identityRealAction_atTime,mfderiv_const]
    rfl
  have hconst : potentialJet (E := E) (fun _ : M => c) p = 0 := mfderiv_const
  rw [hi,hconst]
  change (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p).curryLeft (0:E) (![v] : Fin 1 → E) = 0
  rw [map_zero]
  rfl

theorem identityNativeSymmetry_refutes_literal_uniqueness (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (p : M) (μ : M → D →L[ℝ] ℝ) :
    ∃ (A : RealActions E M) (f g : M → ℝ),
      (∀ t x, μ (atTime A t x) = μ x) ∧ InvariantPotential ψ w A f ∧
        InvariantPotential ψ w A g ∧ f ≠ g := by
  refine ⟨identityRealAction E M,(fun _ => 0),(fun _ => 1),fun _ _ => rfl,
    identityRealAction_has_every_constant_potential ψ w 0,
    identityRealAction_has_every_constant_potential ψ w 1,?_⟩
  intro h
  exact zero_ne_one (congrFun h p)

#print axioms sameNativeFlow_locallyConstant
#print axioms sameNativeCompleteFlow_iff_locallyConstant
#print axioms nativePotential_shift_constant
#print axioms nativeConnectedSymmetry_unique_normalized_potential
#print axioms identityRealAction_has_every_constant_potential
#print axioms identityNativeSymmetry_refutes_literal_uniqueness
end CannasHarness.Smooth.Ch24ActualNoetherFiber
