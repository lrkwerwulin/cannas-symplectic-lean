import CannasHarness.Chapter30ActualCompleteFlowMomentAndEquivariance
import CannasHarness.Chapter30ActualEquivariantCompactMomentField

/-! Genuine equivariant topological circle moment tube around the
original free compact regular zero level. Both directions are defined
from the actual complete flow and the actual original embedded level.
This is NOT yet a smooth/symplectic comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

noncomputable section
open Set Function Topology Metric Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {G E : Type} {M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The original compact embedded zero presentation is homeomorphic
to the literal zero level with its inherited topology. -/
theorem actual_compact_zero_level_inherited_homeomorph
    (i : ClosedSubmanifold F Z E M) (μ : M → ℝ)
    (hLevel : range i.inclusion=μ ⁻¹' {0}) :
    ∃ L : Z ≃ₜ {p : M // μ p=0}, ∀ z : Z, (L z : M)=i.inclusion z := by
  have hI (z : Z) : μ (i.inclusion z)=0 := by
    have h : i.inclusion z∈μ ⁻¹' {0} := by rw [← hLevel]; exact mem_range_self z
    exact Set.mem_singleton_iff.mp h
  let f : Z → {p : M // μ p=0} := fun z => ⟨i.inclusion z,hI z⟩
  have hc : Continuous f := i.closedEmbedding.1.1.continuous.subtype_mk hI
  have hI' : Injective f := fun _ _ h => i.closedEmbedding.2.1
    (congrArg (fun p : {p : M // μ p=0} => (p : M)) h)
  have hS : Surjective f := by
    intro p
    have hp : (p : M)∈range i.inclusion := by rw [hLevel]; exact Set.mem_singleton_iff.mpr p.2
    obtain ⟨z,hz⟩ := hp
    exact ⟨z,Subtype.ext hz⟩
  let hf := (isHomeomorph_iff_continuous_bijective (f:=f)).mpr ⟨hc,hI',hS⟩
  exact ⟨hf.homeomorph f,fun _ => rfl⟩

/-- Construct a genuine equivariant homeomorphism from the original
zero level times one open real interval onto the ENTIRE preimage of
that interval. It sends the zero slice to the original inclusion and
intertwines the actual moment with the second coordinate. No flow,
product or derivative rank is supplied. -/
theorem actual_original_free_circle_moment_topological_tube
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v) :
    ∃ (δ : ℝ) (hδ : 0<δ)
      (e : (Z × Ioo (-δ) δ) ≃ₜ (μ ⁻¹' Ioo (-δ) δ)),
      IsOpen (μ ⁻¹' Ioo (-δ) δ) ∧
      (∀ z (t : Ioo (-δ) δ), μ (e (z,t) : M)=(t : ℝ)) ∧
      (∀ z, (e (z,⟨0,(show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩)⟩) : M)=i.inclusion z) ∧
      ∀ g z (t : Ioo (-δ) δ), (e (φ.action g z,t) : M)=ψ.action g (e (z,t) : M) := by
  have hReg (p : M) (hp : μ p=0) :
      Surjective (show E →L[ℝ] ℝ from mfderiv IE IR μ p) := by
    have hpK : p∈range i.inclusion := by rw [hLevel]; exact Set.mem_singleton_iff.mpr hp
    obtain ⟨z,hz⟩ := hpK
    rw [← hz]
    exact actual_circle_moment_derivative_surjective_of_free ψ w μ (i.inclusion z)
      (actual_circle_ambient_free_on_embedded_level ψ φ i hI hFree z) (hHam (i.inclusion z))
  obtain ⟨c,V,hVeq,hVD,_hSup,hVC⟩ :=
    actual_proper_moment_equivariant_compact_transverse_field ψ μ hμ hProper hInv hReg
  obtain ⟨P⟩ := actual_native_support_closure_complete_flow V hVC
  obtain ⟨L,hL⟩ := actual_compact_zero_level_inherited_homeomorph i μ hLevel
  let δ := c.rIn/3
  have hδ : 0<δ := by dsimp [δ]; linarith [c.rIn_pos]
  have hδc : 2*δ<c.rIn := by dsimp [δ]; linarith [c.rIn_pos]
  let A : Set ℝ := Ioo (-δ) δ
  let U : Set M := μ ⁻¹' A
  have hO : IsOpen U := isOpen_Ioo.preimage hμ.continuous
  have h00 : (0:ℝ)∈A := ⟨by linarith,hδ⟩
  have hClock (p : M) (hp : μ p∈A) (t : ℝ) (ht : t∈A) :
      μ (P.eval (p,t))=μ p+t :=
    actual_native_complete_flow_moment_translation V P μ hμ c hVD δ hδ hδc p hp t ht
  have hz (z : Z) : μ (i.inclusion z)=0 := by
    rw [← hL z]
    exact (L z).2
  have hFμ (z : Z) (t : A) : μ (P.eval (i.inclusion z,(t:ℝ)))=(t:ℝ) := by
    exact (hClock (i.inclusion z) ((hz z).symm ▸ h00) (t:ℝ) t.2).trans
      (by rw [hz,zero_add])
  have hFB (q : Z × A) : P.eval (i.inclusion q.1,(q.2:ℝ))∈U := by
    change μ (P.eval (i.inclusion q.1,(q.2:ℝ)))∈A
    rw [hFμ]
    exact q.2.2
  let f : Z × A → U := fun q => ⟨P.eval (i.inclusion q.1,(q.2:ℝ)), hFB q⟩
  have hInvZero (p : U) : μ (P.eval ((p:M),-μ (p:M)))=0 := by
    have hp : μ (p:M)∈A := p.2
    have hNeg : -μ (p:M)∈A := by
      change -δ < -μ (p:M) ∧ -μ (p:M)<δ
      exact ⟨by linarith [hp.2],by linarith [hp.1]⟩
    exact (hClock (p:M) hp (-μ (p:M)) hNeg).trans (add_neg_cancel _)
  let s : U → {p : M // μ p=0} := fun p => ⟨P.eval ((p:M),-μ (p:M)),hInvZero p⟩
  let g : U → Z × A := fun p => (L.symm (s p),⟨μ (p:M),p.2⟩)
  have hsc : Continuous s :=
    (P.joint.comp (continuous_subtype_val.prodMk
      ((hμ.continuous.comp continuous_subtype_val).neg))).subtype_mk hInvZero
  have hgc : Continuous g :=
    (L.continuous_invFun.comp hsc).prodMk ((hμ.continuous.comp continuous_subtype_val).subtype_mk
      (fun p : U => p.2))
  have hfc : Continuous f :=
    (P.joint.comp ((i.closedEmbedding.1.1.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk
        hFB
  have hGF (q : Z × A) : g (f q)=q := by
    apply Prod.ext
    · change L.symm (s (f q))=q.1
      apply L.injective
      rw [L.apply_symm_apply]
      apply Subtype.ext
      rw [hL]
      change P.eval (P.eval (i.inclusion q.1,(q.2:ℝ)),-μ (P.eval (i.inclusion q.1,(q.2:ℝ))))=
        i.inclusion q.1
      rw [hFμ,← P.time_add,neg_add_cancel,P.zero]
    · apply Subtype.ext
      exact hFμ q.1 q.2
  have hFG (p : U) : f (g p)=p := by
    apply Subtype.ext
    have hLs : i.inclusion (L.symm (s p))=P.eval ((p:M),-μ (p:M)) :=
      ((hL (L.symm (s p))).symm.trans (congrArg
        (fun x : {q : M // μ q=0} => (x:M)) (L.apply_symm_apply (s p))))
    change P.eval (i.inclusion (L.symm (s p)),μ (p:M))=(p:M)
    rw [hLs,← P.time_add,add_neg_cancel,P.zero]
  let e : (Z × A) ≃ₜ U :=
    {toEquiv := ⟨f,g,hGF,hFG⟩
     continuous_toFun := hfc
     continuous_invFun := hgc}
  refine ⟨δ,hδ,e,hO,fun z t => hFμ z t,?_,?_⟩
  · intro z
    exact P.zero (i.inclusion z)
  · intro g z t
    change P.eval (i.inclusion (φ.action g z),(t:ℝ))=ψ.action g (P.eval (i.inclusion z,(t:ℝ)))
    rw [hI]
    exact actual_native_complete_flow_equivariant ψ V P hVeq g (i.inclusion z) (t:ℝ)

#print axioms actual_compact_zero_level_inherited_homeomorph
#print axioms actual_original_free_circle_moment_topological_tube
end CannasHarness.Smooth.Ch30ActualCircleCoupling
