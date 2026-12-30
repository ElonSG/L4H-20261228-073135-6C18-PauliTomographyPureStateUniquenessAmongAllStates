use std::time::Instant;

fn indices(mut mask: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

fn permutations(values: &mut [usize], start: usize, result: &mut Vec<[usize; 6]>) {
    if start == values.len() {
        result.push(values.try_into().unwrap());
        return;
    }
    for j in start..values.len() {
        values.swap(start, j);
        permutations(values, start + 1, result);
        values.swap(start, j);
    }
}

fn graph_rows(code: u16) -> [usize; 6] {
    let mut rows = [0; 6];
    let mut bit = 0;
    for i in 0..6 {
        for j in (i + 1)..6 {
            if ((code >> bit) & 1) != 0 {
                rows[i] |= 1 << j;
                rows[j] |= 1 << i;
            }
            bit += 1;
        }
    }
    rows
}

fn graph_code(rows: &[usize; 6], permutation: &[usize; 6]) -> u16 {
    let mut code = 0;
    let mut bit = 0;
    for i in 0..6 {
        for j in (i + 1)..6 {
            code |= (((rows[permutation[i]] >> permutation[j]) & 1) as u16) << bit;
            bit += 1;
        }
    }
    code
}

fn apply_rows(rows: &[usize; 6], vector: usize) -> usize {
    let mut image = 0;
    for (i, row) in rows.iter().enumerate() {
        image |= (((row & vector).count_ones() as usize) & 1) << i;
    }
    image
}

fn matching(available: u16, size: usize, adjacency: &[u16; 13]) -> bool {
    if size == 0 {
        return true;
    }
    if (available.count_ones() as usize) < 2 * size {
        return false;
    }
    if let Some(vertex) = indices(available as u128).find(|&v| adjacency[v] & available != 0) {
        let remainder = available ^ (1 << vertex);
        for other in indices((adjacency[vertex] & remainder) as u128) {
            if matching(remainder ^ (1 << other), size - 1, adjacency) {
                return true;
            }
        }
        return matching(remainder, size, adjacency);
    }
    false
}

fn graph_with_extras(core: &[usize; 6], images: &[usize; 64], extra: &[usize]) -> [u16; 13] {
    let mut rows = [0; 13];
    for (j, row) in core.iter().enumerate() {
        rows[j] = *row as u16;
    }
    for (j, &label) in extra.iter().enumerate() {
        let row = images[label >> 1];
        rows[6 + j] = row as u16;
        for i in indices(row as u128) {
            rows[i] |= 1 << (6 + j);
        }
        for (i, &old) in extra[..j].iter().enumerate() {
            if (images[label >> 1] & (old >> 1)).count_ones() & 1 != 0 {
                rows[6 + j] |= 1 << (6 + i);
                rows[6 + i] |= 1 << (6 + j);
            }
        }
    }
    rows
}

fn complete_commuting_quartet(mask: u128, images: &[usize; 64]) -> bool {
    let complete: Vec<_> = (1..64).filter(|&x| (mask >> (x << 1)) & 3 == 3).collect();
    for (i, &a) in complete.iter().enumerate() {
        for (j, &b) in complete.iter().enumerate().skip(i + 1) {
            if (images[a] & b).count_ones() & 1 != 0 {
                continue;
            }
            for &c in complete.iter().skip(j + 1) {
                let d = a ^ b ^ c;
                if d > c
                    && (images[a] & c).count_ones() & 1 == 0
                    && (images[b] & c).count_ones() & 1 == 0
                    && (mask >> (d << 1)) & 3 == 3
                {
                    return true;
                }
            }
        }
    }
    false
}

fn has_tight_witness(
    labels: &[usize],
    images: &[usize; 64],
    k: usize,
    available: usize,
    matched: usize,
) -> bool {
    let adjacent = |a: usize, b: usize| (images[a] & b).count_ones() & 1 != 0;
    if k == 0 {
        return labels
            .iter()
            .enumerate()
            .any(|(i, &p)| matched & (1 << i) == 0 && labels.iter().any(|&q| adjacent(p, q)));
    }
    if (available.count_ones() as usize) < 2 * k {
        return false;
    }
    let left = available.trailing_zeros() as usize;
    let tail = available & (available - 1);
    for (i, &p) in labels.iter().enumerate() {
        if tail & (1 << i) != 0
            && adjacent(labels[left], p)
            && has_tight_witness(
                labels,
                images,
                k - 1,
                tail ^ (1 << i),
                matched | (1 << i) | (1 << left),
            )
        {
            return true;
        }
    }
    has_tight_witness(labels, images, k, tail, matched)
}

const BASELINE: usize = 63;

fn frequency_witness(mask: u128, images: &[usize; 64], frequency: usize) -> bool {
    let mut directions = [0; 12];
    let mut count = 0;
    let mut sum = 0;
    for label in indices(mask & !3) {
        let direction = label >> 1;
        if ((direction & frequency).count_ones() as usize & 1) == (label & 1) {
            directions[count] = direction;
            count += 1;
            sum ^= direction;
        }
    }
    count < 4
        || (count == 4 && sum != 0)
        || ((4..=7).contains(&count)
            && has_tight_witness(&directions[..count], images, count - 4, (1 << count) - 1, 0))
}

#[derive(Default, Debug)]
struct Counts {
    checked_prefixes: u64,
    pruned_prefixes: u64,
    bare_leaves: u64,
    labelled_leaves: u64,
    from_short: u64,
    from_fallback: u64,
    from_quartet: u64,
    uncovered: u64,
}

struct Census<'a> {
    graph: &'a [usize; 6],
    images: &'a [usize; 64],
    code: u16,
    core_mask: u128,
    short_frequencies: [usize; 7],
    totals: &'a mut Counts,
}

/// Pairing depends only on the direction. Zero and one are interchangeable
/// on a singleton fibre for this check, whereas a double fibre uses both.
impl Census<'_> {
    fn prune(&mut self, extras: &[usize]) -> bool {
        self.totals.checked_prefixes += 1;
        let graph = graph_with_extras(self.graph, self.images, extras);
        if matching((1 << (6 + extras.len())) - 1, 5, &graph) {
            self.totals.pruned_prefixes += 1;
            return true;
        }
        false
    }

    fn visit(&mut self, start: usize, extras: &mut Vec<usize>) {
        if extras.len() == 6 {
            let graph = graph_with_extras(self.graph, self.images, extras);
            if matching((1 << 12) - 1, 4, &graph) {
                self.totals.bare_leaves += 1;
                self.check_bits(extras, self.core_mask | 2);
            }
            return;
        }
        for direction in start..64 {
            let bit = usize::from(direction.is_power_of_two());
            let representative = 2 * direction + bit;
            extras.push(representative);
            if !self.prune(extras) {
                self.visit(direction + 1, extras);
                if bit == 0 && extras.len() < 6 {
                    extras.push(representative + 1);
                    if !self.prune(extras) {
                        self.visit(direction + 1, extras);
                    }
                    extras.pop();
                }
            }
            extras.pop();
        }
    }

    fn check_bits(&mut self, extras: &[usize], support: u128) {
        match extras {
            [] => self.check_leaf(support),
            [first, second, rest @ ..] if first >> 1 == second >> 1 => {
                self.check_bits(rest, support | (1 << first) | (1 << second));
            }
            [first, rest @ ..] if (first >> 1).is_power_of_two() => {
                self.check_bits(rest, support | (1 << first));
            }
            [first, rest @ ..] => {
                self.check_bits(rest, support | (1 << first));
                self.check_bits(rest, support | (1 << (first + 1)));
            }
        }
    }

    fn check_leaf(&mut self, mask: u128) {
        self.totals.labelled_leaves += 1;
        debug_assert_eq!(mask.count_ones(), 13);
        if self
            .short_frequencies
            .iter()
            .any(|&f| frequency_witness(mask, self.images, f))
        {
            self.totals.from_short += 1;
        } else if let Some(frequency) = (0..64)
            .filter(|f| !self.short_frequencies.contains(f))
            .find(|&f| frequency_witness(mask, self.images, f))
        {
            self.totals.from_fallback += 1;
            let labels: Vec<_> = indices(mask).collect();
            println!("fallback {:04x} {frequency} {labels:?}", self.code);
        } else if complete_commuting_quartet(mask, self.images) {
            self.totals.from_quartet += 1;
            println!("quartet-only {:04x} {mask:032x}", self.code);
        } else {
            self.totals.uncovered += 1;
            println!("uncovered {:04x} {mask:032x}", self.code);
        }
    }
}

fn main() {
    let timer = Instant::now();
    let wanted_code = std::env::args()
        .nth(1)
        .map(|x| u16::from_str_radix(&x, 16).unwrap());
    let mut perms = Vec::new();
    permutations(&mut [0, 1, 2, 3, 4, 5], 0, &mut perms);
    let core_mask = (0..6).fold(0u128, |mask, i| mask | (1 << (2 << i)));
    let short_frequencies = std::array::from_fn(|i| {
        if i == 0 {
            BASELINE
        } else {
            BASELINE ^ (1 << (i - 1))
        }
    });

    for code in (0..32768).filter(|&code| wanted_code.is_none_or(|wanted| code == wanted)) {
        let graph = graph_rows(code);
        let images = std::array::from_fn(|i| apply_rows(&graph, i));
        if images.iter().skip(1).any(|&x| x == 0)
            || perms.iter().any(|p| graph_code(&graph, p) < code)
        {
            continue;
        }
        let mut counts = Counts::default();
        let mut census = Census {
            graph: &graph,
            images: &images,
            code,
            core_mask,
            short_frequencies,
            totals: &mut counts,
        };
        census.visit(1, &mut Vec::with_capacity(6));
        println!("{code:04x} {counts:?}");
    }
    println!("elapsed_seconds {:.6}", timer.elapsed().as_secs_f64());
}
