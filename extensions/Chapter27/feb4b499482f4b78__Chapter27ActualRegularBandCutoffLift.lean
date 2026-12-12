import CannasHarness.Chapter27ActualGlobalScalarLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open Set Filter Topology Function Bundle Metric
open scoped ContDiff Manifold ENat
namespace CannasHarness.Smooth.Ch27RegularBandLift
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Compact native scalar map: every TRUE closed regular band has a
genuine larger CLOSED regular buffer. No finite critical-value listing
is needed: it is derived from the compact original critical image. -/
theorem exists_actual_closed_regular_buffer (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (a b : ℝ) (hab : a ≤ b)
    (hreg : ∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : M, f x ∈ Icc (a-2*ε) (b+2*ε) →
      scalarNativeDifferential (E := E) f x ≠ 0 := by
  let C := {x : M | scalarNativeDifferential (E := E) f x = 0}
  have hC : IsClosed C := by
    have h := (actual_scalar_regular_points_open f hf).isClosed_compl
    simpa only [compl_setOf,not_not,C] using h
  let W := (f '' C)ᶜ
  have hW : IsOpen W := ((hC.isCompact.image hf.continuous).isClosed).isOpen_compl
  have hs : Icc a b ⊆ W := by
    intro t ht hbad
    obtain ⟨x,hx,rfl⟩ := hbad
    exact hreg x ht hx
  obtain ⟨ra,hra,ha⟩ := Metric.isOpen_iff.mp hW a (hs ⟨le_rfl,hab⟩)
  obtain ⟨rb,hrb,hb⟩ := Metric.isOpen_iff.mp hW b (hs ⟨hab,le_rfl⟩)
  let ε := min ra rb / 4
  have he : 0 < ε := by dsimp [ε]; positivity
  have hea : 2*ε < ra := by dsimp [ε]; linarith [min_le_left ra rb]
  have heb : 2*ε < rb := by dsimp [ε]; linarith [min_le_right ra rb]
  refine ⟨ε,he,?_⟩
  intro x hx hzero
  have hW' : f x ∈ W := by
    by_cases hxl : f x < a
    · apply ha
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx.1],by linarith⟩
    by_cases hxr : b < f x
    · apply hb
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith [hx.2]⟩
    · exact hs ⟨le_of_not_gt hxl,le_of_not_gt hxr⟩
  exact hW' ⟨x,hzero,rfl⟩

/-- Smooth TRUE real cutoff: waves are unnecessary; the actual closed
sets are separated and the cutoff is calibrated to the literal band. -/
theorem exists_actual_real_band_cutoff (a b ε : ℝ) (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ t ∈ Icc (a-ε) (b+ε), χ t = 1) ∧
      (∀ t ∉ Ioo (a-2*ε) (b+2*ε), χ t = 0) ∧ ∀ t : ℝ, χ t ∈ Icc 0 1 := by
  have hdis : Disjoint (Ioo (a-2*ε) (b+2*ε))ᶜ (Icc (a-ε) (b+ε)) := by
    apply Set.disjoint_left.mpr
    intro t ht hti
    exact ht ⟨by linarith [hti.1],by linarith [hti.2]⟩
  obtain ⟨χ,hzero,hone,h01⟩ := exists_contMDiffMap_zero_one_of_isClosed IR
    isOpen_Ioo.isClosed_compl isClosed_Icc hdis (n := (⊤ : ℕ∞))
  exact ⟨χ,χ.contMDiff.contDiff,hone,hzero,h01⟩

/-- TRUE global smooth native field, normalized on a BUFFER larger than
the original closed regular band. It satisfies the actual ODE readout
df(V)=χ(f) everywhere and is ZERO whenever the same scalar cutoff is
zero. No section, metric, vector field, regular buffer, cutoff or flow
premise. This step constructs the field only, not yet complete flow. -/
theorem exists_actual_normalized_regular_band_field (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (a b : ℝ) (hab : a ≤ b)
    (hreg : ∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ t ∈ Icc (a-ε) (b+ε), χ t = 1) ∧
        (∀ t ∉ Ioo (a-2*ε) (b+2*ε), χ t = 0) ∧ (∀ t : ℝ, χ t ∈ Icc 0 1) ∧
        ∃ V : SmoothVectorField E M,
          (∀ x : M, scalarNativeDifferential (E := E) f x (V.atPoint x) = χ (f x)) ∧
          (∀ x : M, χ (f x) = 0 → V.atPoint x = 0) ∧
          ∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x (V.atPoint x) = 1 := by
  obtain ⟨ε,hε,hbuf⟩ := exists_actual_closed_regular_buffer f hf a b hab hreg
  obtain ⟨χ,hχ,h1,h0,h01⟩ := exists_actual_real_band_cutoff a b ε hε
  let rhs : M → ℝ := χ ∘ f
  have hR : ContMDiff IE IR ∞ rhs := hχ.contMDiff.comp hf
  have hsupp : tsupport rhs ⊆ f ⁻¹' Icc (a-2*ε) (b+2*ε) := by
    apply closure_minimal _ (isClosed_Icc.preimage hf.continuous)
    intro x hx
    have hr := mem_support.mp hx
    by_contra ho
    exact hr (h0 (f x) (fun h => ho (Ioo_subset_Icc_self h)))
  have hS : tsupport rhs ⊆ {x : M | scalarNativeDifferential (E := E) f x ≠ 0} :=
    fun x hx => hbuf x (hsupp hx)
  obtain ⟨V,hV,hV0⟩ := exists_actual_scalar_native_lift f rhs hf hR hS
  refine ⟨ε,hε,χ,hχ,h1,h0,h01,V,hV,hV0,?_⟩
  intro x hx
  exact (hV x).trans (h1 (f x) ⟨by linarith [hx.1],by linarith [hx.2]⟩)

#print axioms exists_actual_closed_regular_buffer
#print axioms exists_actual_real_band_cutoff
#print axioms exists_actual_normalized_regular_band_field
end CannasHarness.Smooth.Ch27RegularBandLift
