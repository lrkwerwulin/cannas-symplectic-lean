import CannasHarness.Chapter30ActualVectorZeroCouplingPencil

/-! A common true nondegenerate pencil window for all original
compact-level points and every buffered comparison time, in any
finite moment coordinate rank. No off-zero nondegeneracy assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {F Y Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IH" => 𝓘(ℝ,F×Y)

/-- Product compactness of the whole original level and buffered
pencil interval strengthens the true open determinant condition
to one common positive radius in the actual full vector ball. -/
theorem actual_native_vector_affine_pencil_uniform_zero_ball
    (r : ℝ) (hr : 0<r)
    (σ Ω : Form (F×Y) (Z×actualNativeVectorDomainBall Y r) 2)
    (hσ : σ.IsSmooth) (hΩ : Ω.IsSmooth)
    (hND : ∀ s∈Icc (-1:ℝ) 2, ∀ z : Z, actualNativeLeftNondegenerate
      (show (F×Y) [⋀^Fin 2]→L[ℝ]ℝ from
        actualNativeCouplingAffine σ Ω s (z,⟨0,mem_ball_self hr⟩))) :
    ∃ ε : ℝ, 0<ε ∧ ε<r ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : Z×actualNativeVectorDomainBall Y r,
      ‖(p.2:Y)‖<ε → actualNativeLeftNondegenerate
        (show (F×Y) [⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine σ Ω s p) := by
  let A := actualNativeVectorDomainBall Y r
  let N := Z×A
  letI : IsManifold IH ∞ N := by
    have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,Y)) ∞ N :=
      IsManifold.prod (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,Y)) Z A
    rwa [modelWithCornersSelf_prod]
  let t₀ : A := ⟨0,mem_ball_self hr⟩
  let S : Set (ℝ×N) := {q | actualNativeLeftNondegenerate
    (show (F×Y) [⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine σ Ω q.1 q.2)}
  let g : (ℝ×Z)×A→ℝ×N := fun q => (q.1.1,(q.1.2,q.2))
  have hg : Continuous g := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let K : Set (ℝ×Z) := Icc (-1:ℝ) 2 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hO : IsOpen (g ⁻¹' S) := (actual_native_affine_pencil_nondegenerate_isOpen σ Ω hσ hΩ).preimage hg
  have hSub : K ×ˢ {t₀}⊆g ⁻¹' S := by
    rintro ⟨⟨s,z⟩,t⟩ h
    have ht : t=t₀ := mem_singleton_iff.mp h.2
    rw [ht]
    exact hND s h.1.1 z
  obtain ⟨U,V,_hU,hV,hKU,htV,hProd⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hSub
  have h0V : (0:Y)∈(Subtype.val : A→Y) '' V := ⟨t₀,htV (mem_singleton t₀),rfl⟩
  have hV' : IsOpen ((Subtype.val : A→Y) '' V) := A.2.isOpenMap_subtype_val _ hV
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hV'.mem_nhds h0V)
  let ε := min δ r/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεr : ε<r := by dsimp [ε]; linarith [min_le_right δ r]
  have hεδ : ε<δ := by dsimp [ε]; linarith [min_le_left δ r]
  refine ⟨ε,hε,hεr,?_⟩
  intro s hs p hp
  have hb : (p.2:Y)∈Metric.ball 0 δ := by
    change dist (p.2:Y) 0<δ
    rw [dist_zero_right]
    exact hp.trans hεδ
  obtain ⟨t,ht,htp⟩ := hδV hb
  have hpV : p.2∈V := Subtype.ext htp ▸ ht
  have hpUV : ((s,p.1),p.2)∈U ×ˢ V := ⟨hKU ⟨hs,mem_univ _⟩,hpV⟩
  exact hProd hpUV

#print axioms actual_native_vector_affine_pencil_uniform_zero_ball
end CannasHarness.Smooth.Ch30BookCircle
