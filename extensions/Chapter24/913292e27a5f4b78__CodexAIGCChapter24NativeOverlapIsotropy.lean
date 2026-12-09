import CannasHarness.CodexAIGCChapter24NativeSmoothOverlapLift

/-! True isotropy at an overlapping point embeds into both chart
groups by the actual group inclusion and its transporter conjugate.
On a finite invariant open shrink the native smooth overlap lift
intertwines these two actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "F" => (D →L[ℝ] ℝ)

variable {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
  {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The stabilizer of the represented point maps by true transporter
conjugacy to the stabilizer of its shifted representative. In the
commutative case both are the identical subgroup of the ambient group. -/
theorem nativeOverlap_stabilizer_eq (x y : M) (g : G) (hg : ψ.action g x = y) :
    ψ.stabilizer x = ψ.stabilizer y := by
  ext k
  have he : ψ.action k y = ψ.action g (ψ.action k x) := by
    rw [← hg,← ψ.mul,mul_comm k g,ψ.mul]
  change (ψ.action k x = x) ↔ (ψ.action k y = y)
  constructor
  · intro h
    rw [he,h,hg]
  · intro h
    have hEq : ψ.action g (ψ.action k x) = ψ.action g x := he.symm.trans (h.trans hg.symm)
    have hinv (z : M) : ψ.action g⁻¹ (ψ.action g z) = z := by
      rw [← ψ.mul,inv_mul_cancel,ψ.one]
    exact (hinv _).symm.trans ((congrArg (ψ.action g⁻¹) hEq).trans (hinv _))

/-- At the actual overlap point the smooth lift can be restricted to
an invariant open neighborhood where it is equivariant for the same
finite stabilizer, included in the two chart groups by actual
transporter conjugacy. This is not a global chart atlas. -/
theorem exists_nativeOverlapEquivariantLiftPatch
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (hμ : IsMomentMap ψ η μ)
    [Finite ↥(ψ.stabilizer p₁)]
    (u₀ : K₁) (hu₀ : u₀ ∈ S₁.disk) (v₀ : K₂) (hv₀ : v₀ ∈ S₂.disk)
    (g : G) (hg : ψ.action g (S₁.param u₀) = S₂.param v₀) :
    let J := ψ.stabilizer (S₁.param u₀)
    ∃ (l : J →* ψ.stabilizer p₁) (r : J →* ψ.stabilizer p₂),
      Function.Injective l ∧ Function.Injective r ∧
      (∀ h : J, (l h).val = h.val ∧ (r h).val = g * h.val * g⁻¹) ∧
      ∃ Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀,
        (∀ h : J, MapsTo (S₁.linear (l h)) Q.domain Q.domain) ∧
        ∀ h : J, ∀ u ∈ Q.domain,
          nativeOverlapLift S₁ S₂ g (S₁.linear (l h) u) =
            S₂.linear (r h) (nativeOverlapLift S₁ S₂ g u) := by
  dsimp only
  let J := ψ.stabilizer (S₁.param u₀)
  have hLe₁ : J ≤ ψ.stabilizer p₁ :=
    fun k hk ↦ S₁.transports_only u₀ hu₀ u₀ hu₀ k hk
  have hStab : J = ψ.stabilizer (S₂.param v₀) :=
    nativeOverlap_stabilizer_eq _ _ g hg
  have hLe₂ : J ≤ ψ.stabilizer p₂ := by
    intro k hk
    have he : k ∈ ψ.stabilizer (S₂.param v₀) := hStab ▸ hk
    exact S₂.transports_only v₀ hv₀ v₀ hv₀ k he
  let l := Subgroup.inclusion hLe₁
  let r := Subgroup.inclusion hLe₂
  have hl : Function.Injective l := fun _ _ h ↦ Subtype.ext
    (congrArg (fun z : ψ.stabilizer p₁ ↦ z.val) h)
  have hr : Function.Injective r := fun _ _ h ↦ Subtype.ext
    (congrArg (fun z : ψ.stabilizer p₂ ↦ z.val) h)
  letI : Finite ↥J := Finite.of_injective l hl
  obtain ⟨Q⟩ := exists_nativeOverlapLiftPatch S₁ S₂ hμ u₀ hu₀ v₀ hv₀ g hg
  let A₁ := fun h : J ↦ S₁.linear (l h)
  let W : Set K₁ := ⋂ h : J, (A₁ h) ⁻¹' Q.domain
  have hW : IsOpen W := isOpen_iInter_of_finite
    (fun h : J ↦ Q.open_domain.preimage (A₁ h).continuous)
  have hAm (a b : J) (u : K₁) : A₁ (a*b) u = A₁ a (A₁ b u) := by
    change S₁.linear (l (a*b)) u = _
    rw [map_mul]
    exact S₁.linear_mul (l a) (l b) u
  have hA1 (u : K₁) : A₁ 1 u = u := by
    change S₁.linear (l 1) u = u
    rw [map_one]
    exact S₁.linear_one u
  have hWQ : W ⊆ Q.domain := by
    intro u hu
    have hh := mem_iInter.mp hu (1 : J)
    change A₁ 1 u ∈ Q.domain at hh
    rwa [hA1] at hh
  have hW0 : u₀ ∈ W := by
    apply mem_iInter.mpr
    intro h
    change A₁ h u₀ ∈ Q.domain
    have he : S₁.param (A₁ h u₀) = S₁.param u₀ :=
      (S₁.inverse_equivariant (l h) u₀ hu₀).trans h.property
    have hf : A₁ h u₀ = u₀ :=
      S₁.param_injective (S₁.invariant (l h) hu₀) hu₀ he
    rw [hf]
    exact Q.at_base
  have hInv (h : J) : MapsTo (A₁ h) W W := by
    intro u hu
    apply mem_iInter.mpr
    intro k
    change A₁ k (A₁ h u) ∈ Q.domain
    rw [← hAm]
    exact mem_iInter.mp hu (k*h)
  let Q' : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀ :=
    ⟨W,hW,hW0,hWQ.trans Q.in_source,Q.in_gauge.mono hWQ (fun _ h ↦ h),
      Q.lands_in.mono hWQ (fun _ h ↦ h),Q.smooth_lift.mono hWQ,Q.base_lift,
      fun u hu ↦ Q.lifted u (hWQ hu)⟩
  refine ⟨l,r,hl,hr,?_,Q',hInv,?_⟩
  · intro h
    refine ⟨rfl,?_⟩
    change h.val = g * h.val * g⁻¹
    rw [mul_comm g h.val,mul_assoc,mul_inv_cancel,mul_one]
  · intro h u hu
    let b := nativeOverlapInput S₁ g
    let L := nativeOverlapLift S₁ S₂ g
    have huW : u ∈ W := hu
    have hu' : A₁ h u ∈ W := hInv h huW
    have huD := Q.in_source (hWQ huW)
    have hPar : S₁.param (A₁ h u) = ψ.action h.val (S₁.param u) :=
      S₁.inverse_equivariant (l h) u huD
    have hb : b (A₁ h u) = ψ.action h.val (b u) := by
      change ψ.action g (S₁.param (A₁ h u)) = ψ.action h.val (ψ.action g (S₁.param u))
      rw [hPar,← ψ.mul,← ψ.mul]
      rw [mul_comm g h.val]
    have hx := Q.in_gauge (hWQ huW)
    have hxh : ψ.action (r h).val (b u) ∈ S₂.gauge.domain :=
      hb ▸ Q.in_gauge (hWQ hu')
    have hγ : S₂.gauge.move (b (A₁ h u)) = S₂.gauge.move (b u) := by
      rw [hb]
      exact S₂.gauge.move_invariant S₂.keepsGauge (r h) (fun k ↦ mul_comm k (r h).val) (b u) hx hxh
    have hOrbit :
        S₂.param (L (A₁ h u)) = ψ.action h.val (S₂.param (L u)) := by
      rw [Q.lifted _ (hWQ hu'),Q.lifted _ (hWQ huW),hγ,
        hPar,← ψ.mul,← ψ.mul]
      change ψ.action ((S₂.gauge.move (b u) * g) * h.val) (S₁.param u) =
        ψ.action (h.val * (S₂.gauge.move (b u) * g)) (S₁.param u)
      rw [mul_comm (S₂.gauge.move (b u) * g) h.val]
    have hLu := Q.lands_in (hWQ huW)
    have hLA := Q.lands_in (hWQ hu')
    have he := S₂.inverse_equivariant (r h) (L u) hLu
    exact S₂.param_injective hLA (S₂.invariant (r h) hLu) (hOrbit.trans he.symm)

end CannasHarness.Smooth.Ch24FiniteSlice
