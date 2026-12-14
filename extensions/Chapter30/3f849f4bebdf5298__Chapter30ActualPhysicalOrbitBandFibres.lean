import CannasHarness.Chapter30ActualPhysicalOrbitBandProduct

/-! Compare the orbit quotient of the literal physical level with
the fibre of the literal whole-band orbit quotient; it has the
actual subspace topology and representative inclusion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology

section EquivariantHomeo
variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- A given genuine equivariant homeomorphism descends through the
two real orbit quotients, with neither projected atlas supplied. -/
def bookOrbitHomeoOfEquivariant (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) :
    BookBandOrbitQuotient G X ≃ₜ BookBandOrbitQuotient G Y := by
  have he' (g : G) (y : Y) : e.symm (g • y) = g • e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  have h₀ (x y : X) (h : MulAction.orbitRel G X x y) :
      bookBandOrbitClass G (e x) = bookBandOrbitClass G (e y) := by
    obtain ⟨g,hg⟩ := h
    exact (book_band_orbit_class_eq_iff G _ _).mpr ⟨g,(he g y).symm.trans (congrArg e hg)⟩
  have h₁ (x y : Y) (h : MulAction.orbitRel G Y x y) :
      bookBandOrbitClass G (e.symm x) = bookBandOrbitClass G (e.symm y) := by
    obtain ⟨g,hg⟩ := h
    exact (book_band_orbit_class_eq_iff G _ _).mpr ⟨g,(he' g y).symm.trans (congrArg e.symm hg)⟩
  let f := Quotient.lift (fun x => bookBandOrbitClass G (e x)) h₀
  let g := Quotient.lift (fun y => bookBandOrbitClass G (e.symm y)) h₁
  refine ⟨⟨f,g,?_,?_⟩,
    ((book_band_orbit_class_continuous G).comp e.continuous).quotient_lift h₀,
    ((book_band_orbit_class_continuous G).comp e.symm.continuous).quotient_lift h₁⟩
  · intro a
    refine Quotient.inductionOn' a (fun x => ?_)
    change bookBandOrbitClass G (e.symm (e x)) = bookBandOrbitClass G x
    rw [e.symm_apply_apply]
  · intro a
    refine Quotient.inductionOn' a (fun y => ?_)
    change bookBandOrbitClass G (e (e.symm y)) = bookBandOrbitClass G y
    rw [e.apply_symm_apply]

end EquivariantHomeo

section Physical
variable {G M F : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup F]
variable {μ : M → F} {hInv : ∀ (g : G) x, μ (g • x) = μ x} {c : F} {r : ℝ}
local notation "L" => (bookMomentLevelAction μ hInv c)
local notation "U" => (bookMomentBandAction μ hInv c r)
local notation "B" => (BookMomentBall F r)
local notation "Lt" t => (bookMomentLevelAction μ hInv (c+(t:F)))
variable (P : BookActualMomentBandHomeo μ hInv c r)

/-- Inclusion of the true fixed moment level into the true band. -/
def bookActualBandLayerIncl (t : B) (z : Lt t) : U :=
  ⟨z.val,by
    change μ z.val ∈ Metric.ball c r
    have hz : μ z.val = c+(t:F) := z.property
    rw [hz]
    simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using t.property⟩

theorem book_actual_band_layer_inverse_clock (t : B) (z : Lt t) :
    (P.physical.symm (bookActualBandLayerIncl t z)).2 = t := by
  let q := P.physical.symm (bookActualBandLayerIncl t z)
  have hP : P.physical q = bookActualBandLayerIncl t z := P.physical.apply_symm_apply _
  have hC := P.clock q.1 q.2
  have hC' : μ z.val = c+(q.2:F) :=
    (congrArg (fun u : U => μ u.val) hP).symm.trans hC
  exact Subtype.ext (add_left_cancel (hC'.symm.trans z.property))

/-- Restrict the actual band homeomorphism to the same original
physical level at the chosen clock value. -/
def bookActualBandLayerHomeo (t : B) : L ≃ₜ (Lt t) := by
  let f : L → (Lt t) := fun z => ⟨(P.physical (z,t)).val,P.clock z t⟩
  let g : (Lt t) → L := fun z => (P.physical.symm (bookActualBandLayerIncl t z)).1
  have h₀ : Continuous f := (continuous_subtype_val.comp
    (P.physical.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk
      (fun z => P.clock z t)
  have hIn : Continuous (bookActualBandLayerIncl t : (Lt t) → U) :=
    continuous_subtype_val.subtype_mk (fun z : Lt t => (bookActualBandLayerIncl t z).property)
  have h₁ : Continuous g := continuous_fst.comp (P.physical.symm.continuous.comp hIn)
  refine ⟨⟨f,g,?_,?_⟩,h₀,h₁⟩
  · intro z
    change (P.physical.symm (P.physical (z,t))).1 = z
    rw [P.physical.symm_apply_apply]
  · intro z
    apply Subtype.ext
    let a := P.physical.symm (bookActualBandLayerIncl t z)
    change (P.physical (a.1,t)).val = z.val
    have hp : (a.1,t) = a := Prod.ext rfl (book_actual_band_layer_inverse_clock P t z).symm
    exact (congrArg (fun y : L × B => (P.physical y).val) hp).trans
      (congrArg (fun x : U => x.val) (P.physical.apply_symm_apply (bookActualBandLayerIncl t z)))

theorem book_actual_band_layer_homeo_equivariant (t : B) (g : G) (z : L) :
    bookActualBandLayerHomeo P t (g • z) = g • bookActualBandLayerHomeo P t z := by
  apply Subtype.ext
  change (P.physical (g • z,t)).val = (g • P.physical (z,t)).val
  exact congrArg (fun u : U => u.val) (P.equivariant g z t)

/-- This is the actual original fixed-level orbit quotient, not a
replacement type selected as an abstract copy of the base. -/
def bookActualBandLayerOrbitHomeo (t : B) :
    BookBandOrbitQuotient G L ≃ₜ BookBandOrbitQuotient G (Lt t) :=
  bookOrbitHomeoOfEquivariant (bookActualBandLayerHomeo P t)
    (book_actual_band_layer_homeo_equivariant P t)

section Fibre
variable [ContinuousConstSMul G M]
local notation "Q_U" => (BookBandOrbitQuotient G U)
local notation "Q_L" => (BookBandOrbitQuotient G L)
local notation "ν" => (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=c) (r:=r))
local notation "H" => (bookActualMomentBandOrbitProduct P)

/-- The fibre with its induced topology inside the actual total
orbit quotient is the original reference orbit quotient. -/
def bookActualBandProductFibreHomeo (t : B) :
    Q_L ≃ₜ {q : Q_U // ν q = c+(t:F)} := by
  let f : Q_L → {q : Q_U // ν q = c+(t:F)} := fun z =>
    ⟨(H).symm (z,t), (book_actual_moment_band_product_fibre_iff P _ t).mpr
      (congrArg Prod.snd ((H).apply_symm_apply (z,t)))⟩
  let g : {q : Q_U // ν q = c+(t:F)} → Q_L := fun q => (H q.val).1
  have hf : Continuous f := ((H).symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hg : Continuous g := continuous_fst.comp ((H).continuous.comp continuous_subtype_val)
  refine ⟨⟨f,g,?_,?_⟩,hf,hg⟩
  · intro z
    exact congrArg Prod.fst ((H).apply_symm_apply (z,t))
  · intro q
    apply Subtype.ext
    change (H).symm ((H q.val).1,t) = q.val
    have hp : ((H q.val).1,t) = H q.val :=
      Prod.ext rfl ((book_actual_moment_band_product_fibre_iff P q.val t).mp q.property).symm
    exact (congrArg (H).symm hp).trans ((H).symm_apply_apply q.val)

/-- The actual orbit quotient of the actual physical fixed level
is precisely the corresponding fibre in the full band orbit
quotient. This concludes a topological identification only. -/
def bookActualBandLayerQuotientFibreHomeo (t : B) :
    BookBandOrbitQuotient G (Lt t) ≃ₜ {q : Q_U // ν q = c+(t:F)} :=
  (bookActualBandLayerOrbitHomeo P t).symm.trans (bookActualBandProductFibreHomeo P t)

theorem book_actual_band_layer_quotient_fibre_inclusion (t : B) (z : Lt t) :
    (bookActualBandLayerQuotientFibreHomeo P t (bookBandOrbitClass G z)).val =
      bookBandOrbitClass G (bookActualBandLayerIncl t z) := by
  change (H).symm (bookBandOrbitClass G ((bookActualBandLayerHomeo P t).symm z),t) = _
  apply (H).injective
  rw [(H).apply_symm_apply]
  let z₀ := (bookActualBandLayerHomeo P t).symm z
  have h : P.physical (z₀,t) = bookActualBandLayerIncl t z := by
    apply Subtype.ext
    exact congrArg (fun x : (Lt t) => x.val) ((bookActualBandLayerHomeo P t).apply_symm_apply z)
  exact (book_actual_moment_band_product_repr P z₀ t).symm.trans
    (congrArg (fun x : U => H (bookBandOrbitClass G x)) h)

end Fibre
end Physical

end Cannas.ActualBookNearbyFree
