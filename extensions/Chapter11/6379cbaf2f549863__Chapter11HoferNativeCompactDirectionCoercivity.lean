import CannasHarness.Chapter11HoferNativeObservedPositiveEndReturn
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite compact trivialization cover produces actual
normalized native tangent representatives. Intersecting this
compact set with a continuous horizontal kernel yields a uniform
coercivity bound for any continuous positively homogeneous
numerator divided by a strict positive quadratic denominator. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5600000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferEnergy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- Compact collection of native nonzero directions covering
every tangent ray. The unit norms are taken only in actual local
trivializations; no global chart-coordinate norm is assumed. -/
theorem native_compact_tangent_ray_representatives :
    ∃ C : Set TB,IsCompact C ∧ (∀ z∈C,(show E from z.2)≠0) ∧
      ∀ (p : M) (v : E),v≠0→
        ∃ (a : ℝ) (w : E),0<a ∧ (⟨p,w⟩ : TB)∈C ∧ v=a • w := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := fun p : M=>trivializationAt E (TangentSpace IE) p
  have hK (p : M) : ∃ K : Set M,IsCompact K ∧ p∈interior K ∧ K⊆(e p).baseSet :=
    exists_compact_subset (e p).open_baseSet (FiberBundle.mem_baseSet_trivializationAt' p)
  choose K hKc hKp hKe using hK
  have hCover : (univ : Set M)⊆⋃ p,interior (K p) :=
    fun p _=>mem_iUnion.mpr ⟨p,hKp p⟩
  obtain ⟨I,hI⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover
    (fun p=>interior (K p)) (fun _=>isOpen_interior) hCover
  let S := Metric.sphere (0:E) 1
  let u := fun p (z : M×E)=>(⟨z.1,(e p).symmL ℝ z.1 z.2⟩ : TB)
  let C₀ := fun p=>u p '' (K p×ˢ S)
  let C := ⋃ p∈I,C₀ p
  have hC₀ (p : M) : IsCompact (C₀ p) := by
    have hu : ContinuousOn (u p) ((e p).baseSet×ˢ (univ : Set E)) :=
      (e p).continuousOn_symm
    exact ((hKc p).prod (isCompact_sphere _ _)).image_of_continuousOn
      (hu.mono (fun z hz=>⟨hKe p hz.1,mem_univ _⟩))
  have hC : IsCompact C := I.isCompact_biUnion (fun p _=>hC₀ p)
  have hNon₀ (p : M) (z : TB) (hz : z∈C₀ p) : (show E from z.2)≠0 := by
    obtain ⟨x,hx,rfl⟩ := hz
    have hb := hKe p hx.1
    have hN : ‖x.2‖=1 := mem_sphere_zero_iff_norm.mp hx.2
    intro h
    change (show E from (e p).symmL ℝ x.1 x.2)=0 at h
    have he := (e p).continuousLinearMapAt_symmL (R:=ℝ) hb x.2
    have hh : (e p).symmL ℝ x.1 x.2=(0:TangentSpace IE x.1) := h
    rw [hh,map_zero] at he
    rw [←he,norm_zero] at hN
    exact zero_ne_one hN
  refine ⟨C,hC,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hz
    exact hNon₀ p z hp
  · intro p v hv
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp (hI (mem_univ p))
    have hpK : p∈K i := interior_subset hp
    have hb := hKe i hpK
    let v₀ := (e i).continuousLinearMapAt ℝ p v
    have hv₀ : v₀≠0 := by
      intro h
      have he := (e i).symmL_continuousLinearMapAt (R:=ℝ) hb (show TangentSpace IE p from v)
      change (e i).symmL ℝ p v₀=v at he
      rw [h,map_zero] at he
      exact hv he.symm
    let a := ‖v₀‖
    have ha : 0<a := norm_pos_iff.mpr hv₀
    let w₀ := a⁻¹ • v₀
    have hw₀ : w₀∈S := by
      apply mem_sphere_zero_iff_norm.mpr
      change ‖a⁻¹ • v₀‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      exact inv_mul_cancel₀ ha.ne'
    let w : E := (e i).symmL ℝ p w₀
    have hwC₀ : (⟨p,w⟩ : TB)∈C₀ i := ⟨(p,w₀),⟨hpK,hw₀⟩,rfl⟩
    have hwC : (⟨p,w⟩ : TB)∈C := mem_iUnion₂.mpr ⟨i,hi,hwC₀⟩
    refine ⟨a,w,ha,hwC,?_⟩
    have he := (e i).symmL_continuousLinearMapAt (R:=ℝ) hb (show TangentSpace IE p from v)
    change v=a • (show TangentSpace IE p from (e i).symmL ℝ p (a⁻¹ • v₀))
    rw [map_smul,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    exact he.symm

/-- A continuous degree-one gauge is uniformly controlled by the
square root of a strict positive degree-two gauge on the genuine
horizontal directions of a compact finite-dimensional manifold. -/
theorem native_compact_horizontal_homogeneous_coercivity
    (A Q : TB→ℝ) (N : TB×ℝ→ℝ)
    (hA : Continuous A) (hQ : Continuous Q) (hN : Continuous N)
    (hAhom : ∀ (p : M) (a : ℝ) (v : E),A ⟨p,a • v⟩=a*A ⟨p,v⟩)
    (hQhom : ∀ (p : M) (a : ℝ) (v : E),Q ⟨p,a • v⟩=a^2*Q ⟨p,v⟩)
    (hNhom : ∀ (p : M) (a : ℝ),0≤a→∀ (v : E) (t : ℝ),
      N ((⟨p,a • v⟩ : TB),t)=a*N ((⟨p,v⟩ : TB),t))
    (hPos : ∀ (p : M) (v : E),A ⟨p,v⟩=0→v≠0→0<Q ⟨p,v⟩) :
    ∃ C≥0,∀ (p : M) (v : E),A ⟨p,v⟩=0→∀ t∈Icc (0:ℝ) 1,
      N ((⟨p,v⟩ : TB),t)≤C*Real.sqrt (Q ⟨p,v⟩) := by
  obtain ⟨B,hB,hB0,hRep⟩ := native_compact_tangent_ray_representatives (E:=E) (M:=M)
  let Z := B∩A ⁻¹' ({0}:Set ℝ)
  let K := Z×ˢ Icc (0:ℝ) 1
  let r := fun p : TB×ℝ=>N p/Real.sqrt (Q p.1)
  have hZ : IsCompact Z := hB.inter_right (isClosed_singleton.preimage hA)
  have hK : IsCompact K := hZ.prod isCompact_Icc
  have hQ0 (z : TB) (hz : z∈Z) : 0<Q z := by
    rcases z with ⟨p,v⟩
    exact hPos p v (mem_singleton_iff.mp hz.2) (hB0 _ hz.1)
  have hR : ContinuousOn r K :=
    hN.continuousOn.div ((Real.continuous_sqrt.comp (hQ.comp continuous_fst)).continuousOn)
      (fun z hz=>(Real.sqrt_pos.mpr (hQ0 z.1 hz.1)).ne')
  obtain ⟨U,hU⟩ := (hK.image_of_continuousOn hR).bddAbove
  let C := max (0:ℝ) U
  have hC : 0≤C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro p v hv t ht
  by_cases hv0 : v=0
  · subst v
    have hz := hNhom p 0 le_rfl 0 t
    rw [zero_smul,zero_mul] at hz
    rw [hz]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  · obtain ⟨a,w,ha,hw,hev⟩ := hRep p v hv0
    rw [hev,hAhom] at hv
    have hwA : A ⟨p,w⟩=0 := (mul_eq_zero.mp hv).resolve_left ha.ne'
    have hwZ : (⟨p,w⟩ : TB)∈Z := ⟨hw,hwA⟩
    have hPt : ((⟨p,w⟩ : TB),t)∈K := ⟨hwZ,ht⟩
    have hh := (hU (show r ((⟨p,w⟩ : TB),t)∈r '' K from ⟨_,hPt,rfl⟩)).trans (le_max_right (0:ℝ) U)
    change N ((⟨p,w⟩ : TB),t)/Real.sqrt (Q ⟨p,w⟩)≤C at hh
    have hb := (div_le_iff₀ (Real.sqrt_pos.mpr (hQ0 _ hwZ))).mp hh
    rw [hev,hNhom p a ha.le,hQhom,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
    calc
      _≤a*(C*Real.sqrt (Q ⟨p,w⟩)):=mul_le_mul_of_nonneg_left hb ha.le
      _=_:=by ring

#print axioms native_compact_tangent_ray_representatives
#print axioms native_compact_horizontal_homogeneous_coercivity
end CannasHarness.Smooth.Ch11HoferEnergy
