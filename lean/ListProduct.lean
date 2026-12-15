module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace ListProduct

variable {I A B X Y : Type*}

def pairWord (u : I → A) (v : I → B) : I → A × B := fun i => (u i, v i)

def zipEmbedding : ((I → A) × (I → B)) ↪ (I → A × B) where
  toFun p := pairWord p.1 p.2
  inj' := by
    intro p q h
    apply Prod.ext
    · exact funext fun i => congrArg (fun f => (f i).1) h
    · exact funext fun i => congrArg (fun f => (f i).2) h

noncomputable def zipFinset (U : Finset (I → A)) (V : Finset (I → B)) :
    Finset (I → A × B) := (U ×ˢ V).map zipEmbedding

noncomputable def fiber (S : Finset (I → A)) (i : I) (u : I → A) :
    Finset (I → A) := by
  classical
  exact S.filter (fun v => ∀ j, j ≠ i → v j = u j)

theorem mem_fiber {S : Finset (I → A)} {i : I} {u v : I → A} :
    v ∈ fiber S i u ↔ v ∈ S ∧ ∀ j, j ≠ i → v j = u j := by
  classical
  exact Finset.mem_filter

/-- A closed fiber consists of its center and all (open) neighbors. -/
theorem closed_eq_open_add_one {U : Finset (I → A)} {u : I → A}
    (hu : u ∈ U) (i : I) :
    ∃ N : Finset (I → A),
      (∀ v, v ∈ N ↔ v ∈ U ∧ v i ≠ u i ∧ ∀ j, j ≠ i → v j = u j) ∧
      (fiber U i u).card = N.card + 1 := by
  classical
  let F := fiber U i u
  have huF : u ∈ F := mem_fiber.mpr ⟨hu, fun _ _ => rfl⟩
  have hcard : F.card = (F.erase u).card + 1 := by
    rw [Finset.card_erase_of_mem huF]
    exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u, huF⟩)).symm
  refine ⟨F.erase u, ?_, hcard⟩
  intro v
  rw [Finset.mem_erase, show v ∈ F ↔ _ from mem_fiber]
  constructor
  · rintro ⟨hne, hv, h⟩
    refine ⟨hv, ?_, h⟩
    intro hi
    apply hne
    funext j
    by_cases hji : j = i
    · simpa [hji] using hi
    · exact h j hji
  · rintro ⟨hv, hne, h⟩
    exact ⟨fun heq => hne (congrFun heq i), hv, h⟩

theorem mem_zipFinset {U : Finset (I → A)} {V : Finset (I → B)} {w : I → A × B} :
    w ∈ zipFinset U V ↔ ∃ u ∈ U, ∃ v ∈ V, pairWord u v = w := by
  classical
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, hp, hw⟩ := Finset.mem_map.mp h
    exact ⟨u, (Finset.mem_product.mp hp).1, v, (Finset.mem_product.mp hp).2, hw⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact Finset.mem_map.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩

theorem fiber_zip (U : Finset (I → A)) (V : Finset (I → B))
    (i : I) (u : I → A) (v : I → B) :
    fiber (zipFinset U V) i (pairWord u v) = zipFinset (fiber U i u) (fiber V i v) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hw, h⟩ := mem_fiber.mp hw
    obtain ⟨u', hu', v', hv', rfl⟩ := mem_zipFinset.mp hw
    exact mem_zipFinset.mpr ⟨u', mem_fiber.mpr ⟨hu', fun j hj =>
      congrArg Prod.fst (h j hj)⟩, v', mem_fiber.mpr ⟨hv', fun j hj =>
      congrArg Prod.snd (h j hj)⟩, rfl⟩
  · intro hw
    obtain ⟨u', hu', v', hv', rfl⟩ := mem_zipFinset.mp hw
    exact mem_fiber.mpr ⟨mem_zipFinset.mpr ⟨u', (mem_fiber.mp hu').1,
      v', (mem_fiber.mp hv').1, rfl⟩,
      fun j hj => Prod.ext ((mem_fiber.mp hu').2 j hj) ((mem_fiber.mp hv').2 j hj)⟩

theorem card_zip (U : Finset (I → A)) (V : Finset (I → B)) :
    (zipFinset U V).card = U.card * V.card := by
  simp [zipFinset]

/-- Closed coordinate fibers: the vertex itself is counted. -/
def LargeFibers (s : ℕ) (U : Finset (I → A)) : Prop :=
  U.Nonempty ∧ ∀ u ∈ U, ∀ i, s ≤ (fiber U i u).card

theorem largeFibers_zip {a b : ℕ} {U : Finset (I → A)} {V : Finset (I → B)}
    (hU : LargeFibers a U) (hV : LargeFibers b V) : LargeFibers (a*b) (zipFinset U V) := by
  obtain ⟨⟨u, hu⟩, hU⟩ := hU
  obtain ⟨⟨v, hv⟩, hV⟩ := hV
  refine ⟨⟨_, mem_zipFinset.mpr ⟨u, hu, v, hv, rfl⟩⟩, ?_⟩
  intro w hw i
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_zipFinset.mp hw
  rw [fiber_zip, card_zip]
  exact Nat.mul_le_mul (hU s hs i) (hV t ht i)

def productClass (C : Set (X → A)) (D : Set (Y → B)) : Set ((X × Y) → A × B) :=
  {h | ∃ f ∈ C, ∃ g ∈ D, h = fun z => (f z.1, g z.2)}

def Witness (s : ℕ) (C : Set (X → A)) (x : I → X) (U : Finset (I → A)) : Prop :=
  LargeFibers s U ∧ ∀ u ∈ U, ∃ c ∈ C, u = c ∘ x

theorem witness_pair {a b : ℕ} {C : Set (X → A)} {D : Set (Y → B)}
    {x : I → X} {y : I → Y} {U : Finset (I → A)} {V : Finset (I → B)}
    (hU : Witness a C x U) (hV : Witness b D y V) :
    Witness (a*b) (productClass C D) (pairWord x y) (zipFinset U V) := by
  refine ⟨largeFibers_zip hU.1 hV.1, ?_⟩
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_zipFinset.mp hw
  obtain ⟨c, hc, rfl⟩ := hU.2 u hu
  obtain ⟨d, hd, rfl⟩ := hV.2 v hv
  exact ⟨_, ⟨c, hc, d, hd, rfl⟩, rfl⟩

theorem witness_singleton {C : Set (X → A)} (x : I → X) {c : X → A} (hc : c ∈ C) :
    Witness 1 C x {c ∘ x} := by
  classical
  refine ⟨⟨Finset.singleton_nonempty _, ?_⟩, ?_⟩
  · intro u hu i
    exact Finset.card_pos.mpr ⟨u, mem_fiber.mpr ⟨hu, fun _ _ => rfl⟩⟩
  · intro u hu
    exact ⟨c, hc, Finset.mem_singleton.mp hu⟩

theorem witness_restrict {J : Type*} (e : J ↪ I) {s : ℕ} {C : Set (X → A)}
    {x : I → X} {U : Finset (I → A)} (hU : Witness s C x U) :
    ∃ V, Witness s C (x ∘ e) V := by
  classical
  let restrict (u : I → A) : J → A := u ∘ e
  let V := U.image restrict
  refine ⟨V, ⟨hU.1.1.image _, ?_⟩, ?_⟩
  · intro v hv i
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    let F := fiber U (e i) u
    have inj : Set.InjOn restrict (↑F : Set (I → A)) := by
      intro t ht t' ht' eq
      obtain ⟨_, ht⟩ := mem_fiber.mp ht
      obtain ⟨_, ht'⟩ := mem_fiber.mp ht'
      funext j
      by_cases hj : j = e i
      · subst j
        exact congrFun eq i
      · exact (ht j hj).trans (ht' j hj).symm
    have sub : F.image restrict ⊆ fiber V i (restrict u) := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hmem, hfix⟩ := mem_fiber.mp ht
      exact mem_fiber.mpr ⟨Finset.mem_image.mpr ⟨t, hmem, rfl⟩,
        fun j hj => hfix (e j) (fun he => hj (e.injective he))⟩
    have hcard := Finset.card_image_of_injOn (f := restrict) inj
    exact (hU.1.2 u hu (e i)).trans (hcard ▸ Finset.card_le_card sub)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c, hc, rfl⟩ := hU.2 u hu
    exact ⟨c, hc, rfl⟩

/-- A witness of closed fiber size at least s on distinct inputs, at every length. -/
def Rich (s : ℕ) (C : Set (X → A)) : Prop :=
  ∀ n : ℕ, ∃ x : Fin n → X, Function.Injective x ∧ ∃ U, Witness s C x U

theorem rich_of_unbounded {s : ℕ} {C : Set (X → A)}
    (hC : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ∃ x : Fin m → X,
      Function.Injective x ∧ ∃ U, Witness s C x U) : Rich s C := by
  intro n
  obtain ⟨m, hnm, x, hx, U, hU⟩ := hC n
  let e : Fin n ↪ Fin m :=
    ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩, by
      intro i j h
      exact Fin.ext (congrArg (fun q : Fin m => q.val) h)⟩
  exact ⟨x ∘ e, hx.comp e.injective, witness_restrict e hU⟩

theorem rich_mono {s t : ℕ} {C : Set (X → A)} (h : s ≤ t) (hC : Rich t C) :
    Rich s C := by
  intro n
  obtain ⟨x, hx, U, hU, hC⟩ := hC n
  exact ⟨x, hx, U, ⟨hU.1, fun u hu i => h.trans (hU.2 u hu i)⟩, hC⟩

theorem rich_product {a b : ℕ} {C : Set (X → A)} {D : Set (Y → B)}
    (hC : Rich a C) (hD : Rich b D) : Rich (a*b) (productClass C D) := by
  intro n
  obtain ⟨x, hx, U, hU⟩ := hC n
  obtain ⟨y, _, V, hV⟩ := hD n
  exact ⟨pairWord x y, by intro i j h; exact hx (congrArg Prod.fst h), _, witness_pair hU hV⟩

theorem rich_product_fixed_left {b : ℕ} {C : Set (X → A)} {D : Set (Y → B)}
    (x₀ : X) {c : X → A} (hc : c ∈ C) (hD : Rich b D) : Rich b (productClass C D) := by
  intro n
  obtain ⟨y, hy, V, hV⟩ := hD n
  refine ⟨pairWord (fun _ => x₀) y, by intro i j h; exact hy (congrArg Prod.snd h),
    zipFinset {c ∘ (fun _ => x₀)} V, ?_⟩
  simpa only [Nat.one_mul] using witness_pair (witness_singleton (fun _ => x₀) hc) hV

theorem rich_product_fixed_right {a : ℕ} {C : Set (X → A)} {D : Set (Y → B)}
    (y₀ : Y) {d : Y → B} (hd : d ∈ D) (hC : Rich a C) : Rich a (productClass C D) := by
  intro n
  obtain ⟨x, hx, U, hU⟩ := hC n
  refine ⟨pairWord x (fun _ => y₀), by intro i j h; exact hx (congrArg Prod.fst h),
    zipFinset U {d ∘ (fun _ => y₀)}, ?_⟩
  simpa only [Nat.mul_one] using witness_pair hU (witness_singleton (fun _ => y₀) hd)

/-- Given minimal-list-size obstructions in the factors, every strictly shorter
positive list has unbounded DS dimension in the product. The DS/PAC equivalence
is a cited external theorem, not an axiom of this Lean project. -/
theorem product_obstruction {a b k : ℕ} {C : Set (X → A)} {D : Set (Y → B)}
    (x₀ : X) (y₀ : Y) {c : X → A} {d : Y → B} (hc : c ∈ C) (hd : d ∈ D)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hlt : k < a*b)
    (hC : 1 < a → Rich a C) (hD : 1 < b → Rich b D) :
    Rich (k+1) (productClass C D) := by
  have step : k+1 ≤ a*b := hlt
  apply rich_mono step
  by_cases ha1 : a = 1
  · subst a
    have hb1 : 1 < b := by simp only [Nat.one_mul] at hlt; omega
    simpa only [Nat.one_mul] using rich_product_fixed_left x₀ hc (hD hb1)
  · by_cases hb1 : b = 1
    · subst b
      have ha2 : 1 < a := by omega
      simpa only [Nat.mul_one] using rich_product_fixed_right y₀ hd (hC ha2)
    · exact rich_product (hC (by omega)) (hD (by omega))

/-- Pointwise core of the product-learner upper bound: product lists have
exact product size, and success is precisely joint component success. -/
theorem paired_lists (s : Finset A) (t : Finset B) (a : A) (b : B) :
    (s ×ˢ t).card = s.card * t.card ∧
    ((a,b) ∈ s ×ˢ t ↔ a ∈ s ∧ b ∈ t) :=
  ⟨Finset.card_product _ _, Finset.mem_product⟩

end ListProduct
