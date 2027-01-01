// SPDX-License-Identifier: CC-BY-4.0

fn mobius(mut value: i128) -> i128 {
    let mut sign = 1;
    let mut divisor = 2;
    while divisor * divisor <= value {
        if value % divisor == 0 {
            value /= divisor;
            if value % divisor == 0 {
                return 0;
            }
            sign = -sign;
        }
        divisor += 1;
    }
    if value > 1 {
        sign = -sign;
    }
    sign
}

fn coefficient(d: i128, cutoff: i128) -> (i128, i128) {
    let frequencies = (1..=cutoff).filter(|e| e * e % (d * d) == 0);
    let denominator = frequencies.clone().map(|e| e * e).product();
    let numerator = frequencies.map(|e| mobius(e) * (denominator / (e * e))).sum();
    (numerator, denominator)
}

fn main() {
    for (d, cutoff, expected_num, expected_den) in [(2, 2, -1, 4), (5, 10, -3, 100), (6, 18, 1, 36)] {
        let quotient = cutoff / d;
        let (numerator, denominator) = coefficient(d, cutoff);
        assert_eq!(numerator * expected_den, expected_num * denominator);
        let signed_num = mobius(d) * numerator;
        let bound_num = 2 * quotient + 7;
        let bound_den = 3 * (2 * quotient + 1) * d * d;
        assert!(signed_num * bound_den >= denominator * bound_num);
        println!("d={d} X={cutoff} coefficient={expected_num}/{expected_den} lower={bound_num}/{bound_den}");
    }
    assert_eq!(coefficient(5, 4), (0, 1));
    println!("d=5 X=4 coefficient=0, outside the hypothesis d <= X");
}
